import MeaningGraph
import TrustAnnotations
import TrustExtractor.Util

/-!
# Restored hashes: what a declaration's meaning hash would be if its bridged roots had not changed

In an environment holding a library and the bridges of a dependency's update (mathlib-bridges:
goals stated by TrustAnnotations' `bridge_import`, each with the old meaning hash of a rewritten
declaration, and `@[bridge]` theorems proving them), the facet `bridge.restored` gives each project
declaration resting on a proved root the meaning hash it has when each such root keeps its old hash
(`MeaningGraph.Hash.Walk.restore`). When that is a record's hash, the declaration differs from the
version the record was made on only at those roots, whose old and new versions are proved equal, or
for a structure proved to correspond: an evidence store can carry the record (S3).

A root counts when its bridge rests on Lean's standard axioms only and its `OLD` copy has, here, the
old hash its goal records: the copy is the old version itself. Each has a relation:

* `defeq` when its old and new versions are definitionally equal (checked with a bounded budget): a
  carry through such roots alone is exact;
* `eq` when they are proved equal otherwise: a carry rests on congruence;
* `up-to` for a structure: the two have the same data fields and equivalent `Prop` fields, and its
  constructor and recursor keep their positions in its block: a carry rests on transport along that
  correspondence. A declaration that matches on the structure binds its `Prop` fields with their
  types, and is not restored.

A row's relation is the weakest of its roots'.
-/

namespace TrustExtractor.Restored

open Lean Meta MeaningGraph.Hash

/-- A rewritten declaration whose old and new versions a bridge proves equal, or for a structure,
corresponding. -/
structure Root where
  of : Name
  old : Name
  oldHash : UInt64
  bridge : Name
  /-- `defeq`, `eq`, or `up-to` for a structure. -/
  relation : String

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A 64-bit hash from its 16 hexadecimal digits. -/
def parseHex16 (s : String) : Option UInt64 := do
  guard (s.length == 16)
  let n ← s.foldl (init := some 0) fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return a * 16 + d
  return n.toUInt64

/-- The weakest of some relations: `up-to`, then `eq`, then `defeq`. -/
def weakest (rels : Array String) : String :=
  if rels.contains "up-to" then "up-to" else if rels.contains "eq" then "eq" else "defeq"

/-- A goal as `bridge_import` records it. -/
structure Goal where
  of : Name
  old : Name
  oldHash : UInt64
  relation : String

/-- The bridged roots of the environment: each goal with an old hash that a `@[bridge]` theorem
resting on Lean's standard axioms proves, whose `OLD` copy has that hash here, once per declaration. -/
def roots (env : Environment) (defeqHeartbeats : Nat := 200000) : IO (Array Root) := do
  let es := TrustAnnotations.entries env
  let mut goals : Std.HashMap Name Goal := {}
  for e in es do
    if e.attr == `bridge_goal then
      let some p := (Json.parse e.payload).toOption | continue
      let (.ok of, .ok old, .ok h) := (p.getObjValAs? String "of", p.getObjValAs? String "old",
        p.getObjValAs? String "oldHash") | continue
      let some oldHash := parseHex16 h | continue
      let relation := (p.getObjValAs? String "relation").toOption.getD "eq"
      goals := goals.insert e.decl { of := of.toName, old := old.toName, oldHash := oldHash, relation := relation }
  let mut proved : Array (Goal × Name) := #[]
  for b in es do
    unless b.attr == `bridge do continue
    let some g := ((Json.parse b.payload).toOption.bind fun p => (p.getObjValAs? String "goal").toOption) | continue
    let some goal := goals.get? g.toName | continue
    if proved.any (·.1.of == goal.of) then continue
    let axs ← runCoreM env (collectAxioms b.decl)
    unless axs.all standardAxioms.contains do continue
    proved := proved.push (goal, b.decl)
  -- the old copies, hashed here
  let w ← runMetaM env ((Walk.new env).visit (proved.map (·.1.old) |>.filter env.contains))
  let mut out : Array Root := #[]
  for (g, bridge) in proved do
    unless w.meaning? g.old == some g.oldHash do continue
    if g.relation == "up-to" then
      unless (env.find? g.of).any (· matches .inductInfo _) do continue
      out := out.push { of := g.of, old := g.old, oldHash := g.oldHash, bridge, relation := "up-to" }
    else
      let defeq ← runMetaM env do
        let some info := env.find? g.of | return false
        let us := info.levelParams.map Level.param
        try
          withTheReader Core.Context (fun c => { c with maxHeartbeats := defeqHeartbeats * 1000 }) do
            withTransparency .default <| isDefEq (mkConst g.old us) (mkConst g.of us)
        catch _ => return false
      out := out.push { of := g.of, old := g.old, oldHash := g.oldHash, bridge,
                        relation := if defeq then "defeq" else "eq" }
  return out

/-- The facet's rows: each of `names` resting on a bridged root, with its restored meaning hash, the
weakest relation of the roots it rests on, and those roots with their bridges. `walk` is the walk
that hashed them, `fresh` a walk not yet visited, under the same rule. -/
def rows (env : Environment) (fresh walk : Walk) (names : Array Name) (rs : Array Root) :
    IO (Array Json) := do
  if rs.isEmpty then return #[]
  let w ← runMetaM env ((fresh.restore (rs.map fun r => (r.of, r.oldHash))).visit names)
  let targets : Std.HashSet Name := rs.foldl (·.insert ·.of) {}
  let reach := w.reaching targets names
  let byOf : Std.HashMap Name Root := rs.foldl (fun m r => m.insert r.of r) {}
  return names.filterMap fun n => do
    let restored ← w.meaning? n
    let now ← walk.meaning? n
    guard (restored != now)
    let used := (reach.getD n #[]).filterMap byOf.get?
    some (Json.mkObj [("decl", toJson n.toString), ("hash", toJson (hex16 restored)),
      ("relation", toJson (weakest (used.map (·.relation)))),
      ("bridges", Json.arr (used.map fun r => Json.mkObj [("theorem", toJson r.bridge.toString),
        ("of", toJson r.of.toString), ("oldHash", toJson (hex16 r.oldHash)), ("relation", toJson r.relation)]))])

/-- `trust-extract bridge-restored`: the restored hashes of named declarations, with their current
meaning hashes and the bridged roots of the environment, as JSON. -/
def run (imports : Array Name) (namesFile out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  let names : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile namesFile))))
  let names := names.map String.toName |>.filter env.contains
  let rs ← roots env
  let walk ← runMetaM env ((Walk.new env).visit names)
  let rows ← rows env (Walk.new env) walk names rs
  IO.FS.writeFile out (Json.mkObj [("roots", Json.arr (rs.map fun r => Json.mkObj [("of", toJson r.of.toString),
      ("bridge", toJson r.bridge.toString), ("oldHash", toJson (hex16 r.oldHash)), ("relation", toJson r.relation)])),
    ("now", Json.mkObj (names.toList.map fun n => (n.toString, toJson ((walk.meaning? n).map hex16)))),
    ("restored", Json.arr rows)]).pretty
  IO.println s!"{rs.size} bridged roots; {rows.size} of {names.size} declarations rest on them"

end TrustExtractor.Restored
