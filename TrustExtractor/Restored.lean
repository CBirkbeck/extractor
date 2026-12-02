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
version the record was made on only at those roots, whose old and new versions are proved equal: an
evidence store can carry the record (S3).

A root counts when its bridge rests on Lean's standard axioms only. Each is marked `defeq` when its
old and new versions are definitionally equal (checked with a bounded budget): a carry through such
roots alone is exact; through others, it rests on congruence (S3's `eq`).
-/

namespace TrustExtractor.Restored

open Lean Meta MeaningGraph.Hash

/-- A rewritten declaration whose old and new versions a bridge proves equal. -/
structure Root where
  of : Name
  old : Name
  oldHash : UInt64
  bridge : Name
  defeq : Bool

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

/-- The bridged roots of the environment: each goal with an old hash that a
`@[bridge]` theorem resting on Lean's standard axioms proves, once per declaration. -/
def roots (env : Environment) (defeqHeartbeats : Nat := 200000) : IO (Array Root) := do
  let es := TrustAnnotations.entries env
  let field (payload : String) (k : String) : Option String :=
    (Json.parse payload).toOption.bind fun p => (p.getObjValAs? String k).toOption
  let mut goals : Std.HashMap Name (Name × Name × String) := {}
  for e in es do
    if e.attr == `bridge_goal then
      if let (some of, some old, some h) := (field e.payload "of", field e.payload "old", field e.payload "oldHash") then
        if h != "" then goals := goals.insert e.decl (of.toName, old.toName, h)
  let mut out : Array Root := #[]
  for b in es do
    unless b.attr == `bridge do continue
    let some g := field b.payload "goal" | continue
    let some (of, old, h) := goals.get? g.toName | continue
    let some oldHash := parseHex16 h | continue
    if out.any (·.of == of) then continue
    let axs ← runCoreM env (collectAxioms b.decl)
    unless axs.all standardAxioms.contains do continue
    let defeq ← runMetaM env do
      let some info := env.find? of | return false
      let us := info.levelParams.map Level.param
      try
        withTheReader Core.Context (fun c => { c with maxHeartbeats := defeqHeartbeats * 1000 }) do
          withTransparency .default <| isDefEq (mkConst old us) (mkConst of us)
      catch _ => return false
    out := out.push { of, old, oldHash, bridge := b.decl, defeq }
  return out

/-- The facet's rows: each of `names` resting on a bridged root, with its restored meaning hash, the
roots it rests on and their bridges. `walk` is the walk that hashed them, `fresh` a walk not yet
visited, under the same rule. -/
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
      ("defeq", toJson (used.all (·.defeq))),
      ("bridges", Json.arr (used.map fun r => Json.mkObj [("theorem", toJson r.bridge.toString),
        ("of", toJson r.of.toString), ("oldHash", toJson (hex16 r.oldHash)), ("defeq", toJson r.defeq)]))])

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
      ("bridge", toJson r.bridge.toString), ("oldHash", toJson (hex16 r.oldHash)), ("defeq", toJson r.defeq)])),
    ("now", Json.mkObj (names.toList.map fun n => (n.toString, toJson ((walk.meaning? n).map hex16)))),
    ("restored", Json.arr rows)]).pretty
  IO.println s!"{rs.size} bridged roots; {rows.size} of {names.size} declarations rest on them"

end TrustExtractor.Restored
