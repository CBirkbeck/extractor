import Lean
import MeaningGraph
import TrustExtractor.Util

/-!
# Bridges: the cone of an old version, for `bridge_import`

A bridge proves that the old version of a declaration equals the new one, or for a structure that
the two correspond (TrustAnnotations' `bridge_import`, `@[bridge]`). Rebuilding the old version in the new environment needs its old
kernel terms, and those of every constant it refers to that differs between the two versions:
the **cone**. Finding it takes both versions, each on its own toolchain, so it is computed in
rounds by a driver, from three subcommands:

* `bridge-closure` (old version): the usage closure of some constants, each with its kind, meaning
  hash, the constants its content refers to, whether an inductive type is a structure (one
  constructor, no indices, not recursive, alone in its block), and a constructor's or recursor's
  inductive type. A definition's content is its type and value, a
  theorem's its statement, and also its proof when the theorem is listed in `--proofs` (a theorem
  whose statement changed needs its proof rebuilt too).
* `bridge-hashes` (either version): the kind and meaning hash of named constants, when they exist.
* `bridge-export` (old version): the cone file `bridge_import` reads: the kernel terms of the named
  constants, with their old meaning hashes, and the goals asked for. Definitions, theorems and
  structures (with their constructors and recursors) can be rebuilt.

Hashes are the rule's (`MeaningGraph.Hash`), so the old version's must be computed by a build of
the same rule on the old toolchain.
-/

namespace TrustExtractor.Bridge

open Lean Meta MeaningGraph.Hash

structure Config where
  imports : Array Name := #[]
  out : System.FilePath := "bridge.json"
  /-- A JSON array of names: the constants to start from (`closure`), or to hash or export. -/
  names : Option System.FilePath := none
  /-- `closure`: theorems whose proofs are part of their content. -/
  proofs : Option System.FilePath := none
  /-- `export`: the declarations to state a goal for. -/
  goals : Option System.FilePath := none
  /-- `export`: the namespace of the rebuilt constants (`<ns>.OLD.c`, `<ns>.goal.c`). -/
  ns : String := ""
  /-- `export`: what the old version is, recorded in the file and on every goal. -/
  fromLibrary : String := ""
  fromCommit : String := ""

def encName (n : Name) : Json :=
  Json.arr (n.components.toArray.map fun
    | .str _ s => Json.str s
    | .num _ k => toJson k
    | .anonymous => Json.null)

/-- Whether `n` is a structure: an inductive type alone in its block, with one constructor, no
indices, not recursive. -/
def isStructure (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo v) => v.all.length == 1 && v.ctors.length == 1 && v.numIndices == 0 && !v.isRec && v.numNested == 0
  | _ => false

/-- The inductive type a constructor or recursor belongs to. -/
def inductOf? : ConstantInfo → Option Name
  | .ctorInfo v => some v.induct
  | .recInfo v => v.all.head?
  | _ => none

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "defn" | .opaqueInfo _ => "opaque" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- The constants `e` refers to, and the structures its projections name. -/
def refsOf (e : Expr) (acc : NameSet) : NameSet := Id.run do
  let mut s := e.foldConsts acc fun n s => s.insert n
  let mut todo := #[e]
  let mut seen : Std.HashSet UInt64 := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains (hash x) then continue
    seen := seen.insert (hash x)
    match x with
    | .proj st _ b => s := s.insert st; todo := todo.push b
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  return s

/-- What a constant's content refers to. -/
def contentRefs (env : Environment) (proofs : NameSet) (n : Name) : NameSet := Id.run do
  let some info := env.find? n | return {}
  let mut s : NameSet := refsOf info.type {}
  match info with
  | .thmInfo v => if proofs.contains n then s := refsOf v.value s
  | .defnInfo v => s := refsOf v.value s
  | .opaqueInfo v => s := refsOf v.value s
  | .inductInfo v =>
    for t in v.all do
      if let some (.inductInfo w) := env.find? t then
        s := (refsOf w.type s).insert t
        for c in w.ctors do
          if let some ci := env.find? c then s := (refsOf ci.type s).insert c
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v => for t in v.all do s := s.insert t
  | _ => pure ()
  return s

/-! ## Expressions as a DAG, the format `bridge_import` decodes -/

structure Enc where
  levels : Array Json := #[]
  levelIdx : Std.HashMap Level Nat := {}
  exprs : Array Json := #[]
  exprIdx : Std.HashMap ExprStructEq Nat := {}

abbrev EncM := StateM Enc

partial def encLevel (l : Level) : EncM Nat := do
  if let some i := (← get).levelIdx.get? l then return i
  let j ← match l with
    | .zero => pure (Json.arr #["zero"])
    | .succ a => do pure (Json.arr #["succ", toJson (← encLevel a)])
    | .max a b => do pure (Json.arr #["max", toJson (← encLevel a), toJson (← encLevel b)])
    | .imax a b => do pure (Json.arr #["imax", toJson (← encLevel a), toJson (← encLevel b)])
    | .param n => pure (Json.arr #["param", encName n])
    | .mvar _ => pure (Json.arr #["mvar"])
  -- The index is read before the push: `s.levels.size` after it would keep the array shared, and
  -- the push would copy it, at every node.
  modifyGet fun s =>
    let i := s.levels.size
    (i, { s with levels := s.levels.push j, levelIdx := s.levelIdx.insert l i })

def encBinder : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

partial def encExpr (e : Expr) : EncM Nat := do
  if let some i := (← get).exprIdx.get? e then return i
  let j ← match e with
    | .bvar i => pure (Json.arr #["bvar", toJson i])
    | .sort l => do pure (Json.arr #["sort", toJson (← encLevel l)])
    | .const n ls => do pure (Json.arr #["const", encName n, toJson (← ls.toArray.mapM encLevel)])
    | .app f a => do pure (Json.arr #["app", toJson (← encExpr f), toJson (← encExpr a)])
    | .lam n t b bi => do
      pure (Json.arr #["lam", encName n, encBinder bi, toJson (← encExpr t), toJson (← encExpr b)])
    | .forallE n t b bi => do
      pure (Json.arr #["pi", encName n, encBinder bi, toJson (← encExpr t), toJson (← encExpr b)])
    | .letE n t v b nd => do
      pure (Json.arr #["let", encName n, toJson (← encExpr t), toJson (← encExpr v), toJson (← encExpr b), toJson nd])
    | .lit (.natVal k) => pure (Json.arr #["nat", toJson (toString k)])
    | .lit (.strVal s) => pure (Json.arr #["str", Json.str s])
    | .mdata _ b => do pure (Json.arr #["alias", toJson (← encExpr b)])
    | .proj s i b => do pure (Json.arr #["proj", encName s, toJson i, toJson (← encExpr b)])
    | .fvar _ | .mvar _ => pure (Json.arr #["bad"])
  -- As in `encLevel`: the index is read before the push, which is then in place.
  modifyGet fun s =>
    let i := s.exprs.size
    (i, { s with exprs := s.exprs.push j, exprIdx := s.exprIdx.insert e i })

def encHints : ReducibilityHints → Json
  | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => toJson h.toNat

/-! ## The subcommands -/

def readNames (path : System.FilePath) : IO (Array String) := do
  IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile path))))

/-- Each constant of `env` by its printed name, the form the driver's files use. -/
def byString (env : Environment) : Std.HashMap String Name := Id.run do
  let mut m : Std.HashMap String Name := {}
  for md in env.header.moduleData do
    for n in md.constNames do m := m.insert n.toString n
  return m

def load (cfg : Config) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (cfg.imports.map ({ module := · })) {} (loadExts := true)

def resolve (m : Std.HashMap String Name) (names : Array String) : IO (Array Name) :=
  names.mapM fun s => match m.get? s with
    | some n => pure n
    | none => throw (IO.userError s!"unknown constant {s}")

def closure (cfg : Config) : IO Unit := do
  let env ← load cfg
  let m := byString env
  let roots ← resolve m (← readNames cfg.names.get!)
  let proofs : NameSet := (← match cfg.proofs with
    | some p => do resolve m (← readNames p)
    | none => pure #[]).foldl (·.insert ·) {}
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for r in contentRefs env proofs n do
      if !seen.contains r then todo := todo.push r
  let names := seen.toArray
  let w ← runMetaM env ((Walk.new env).visit names)
  let rows := names.filterMap fun n => do
    let info ← env.find? n
    let ind := (inductOf? info).getD n
    some (n.toString, Json.mkObj ([("kind", Json.str (kindOf info)), ("hash", toJson ((w.hash? n).map hex16)),
      ("refs", Json.arr ((contentRefs env proofs n).toArray.map (Json.str ·.toString)))] ++
      (if info matches .inductInfo _ then [("structure", toJson (isStructure env n))] else []) ++
      (if (inductOf? info).isSome then [("induct", Json.str ind.toString), ("structure", toJson (isStructure env ind))] else [])))
  IO.FS.writeFile cfg.out (Json.mkObj rows.toList).compress
  IO.println s!"closure of {roots.size} constants: {names.size}"

def hashes (cfg : Config) : IO Unit := do
  let env ← load cfg
  let m := byString env
  let names ← readNames cfg.names.get!
  let present := names.filterMap m.get?
  let w ← runMetaM env ((Walk.new env).visit present)
  let rows := present.filterMap fun n => do
    let info ← env.find? n
    some (n.toString, Json.mkObj [("kind", Json.str (kindOf info)), ("hash", toJson ((w.hash? n).map hex16))])
  IO.FS.writeFile cfg.out (Json.mkObj rows.toList).compress
  IO.println s!"{present.size} of {names.size} constants exist here"

def exportCone (cfg : Config) : IO Unit := do
  let env ← load cfg
  let m := byString env
  let names ← resolve m (← readNames cfg.names.get!)
  let goals : NameSet := (← match cfg.goals with
    | some p => do resolve m (← readNames p)
    | none => pure #[]).foldl (·.insert ·) {}
  let w ← runMetaM env ((Walk.new env).visit names)
  let enc (info : ConstantInfo) : EncM Json := do
    let base := [("name", encName info.name), ("kind", Json.str (kindOf info)),
      ("levelParams", Json.arr (info.levelParams.toArray.map encName)), ("type", toJson (← encExpr info.type)),
      ("oldHash", toJson ((w.hash? info.name).map hex16)), ("goal", toJson (goals.contains info.name))]
    let extra ← match info with
      | .defnInfo v => do pure [("value", toJson (← encExpr v.value)), ("hints", encHints v.hints)]
      | .thmInfo v => do pure [("value", toJson (← encExpr v.value))]
      | .inductInfo v => do
        let c := (env.find? v.ctors.head!).get!
        pure [("numParams", toJson v.numParams),
          ("ctor", Json.mkObj [("name", encName c.name), ("type", toJson (← encExpr c.type))])]
      | .ctorInfo v => pure [("induct", encName v.induct)]
      | .recInfo v => pure [("induct", encName v.all.head!)]
      | _ => pure []
    return Json.mkObj (base ++ extra)
  let rebuildable (n : Name) : Bool := match env.find? n with
    | some (.defnInfo _) | some (.thmInfo _) => true
    | some (.inductInfo _) => isStructure env n
    | some i => (inductOf? i).any (isStructure env)
    | none => false
  let bad := names.filter (!rebuildable ·)
  unless bad.isEmpty do
    throw (IO.userError s!"only definitions, theorems and structures can be rebuilt; not {bad.extract 0 5}")
  let (consts, st) := (names.mapM fun n => enc (env.find? n).get!).run {}
  IO.FS.writeFile cfg.out (Json.mkObj [("spec", "ltb-bridge-cone/1"), ("namespace", Json.str cfg.ns),
    ("from", Json.mkObj [("library", Json.str cfg.fromLibrary), ("commit", Json.str cfg.fromCommit),
      ("toolchain", Json.str Lean.versionString)]),
    ("hasher", Json.mkObj [("meaning", Json.str Rule.meaning.name)]),
    ("levels", Json.arr st.levels), ("exprs", Json.arr st.exprs), ("consts", Json.arr consts)]).compress
  IO.println s!"exported {names.size} constants ({goals.size} goals): {st.exprs.size} expression nodes"

end TrustExtractor.Bridge
