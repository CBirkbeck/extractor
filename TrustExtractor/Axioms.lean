import Lean

/-!
# The axioms of many declarations, in one walk

`Lean.collectAxioms` gives the axioms a declaration depends on, transitively. Up to Lean 4.37 it
looked an imported declaration up in a table each module stored when it was compiled
(`exportedAxiomsExt`). Lean 4.38 drops that table: each call walks the declaration's whole closure,
proofs included, with an empty cache. The axioms facet asks for every project declaration of a part,
so on Tau Ceti (136,205 declarations in one part, each resting on a large part of Mathlib) the facet
did not finish in two hours where it took seconds on 4.37.

`collectMany` walks once, with one cache for all the declarations, as `lake collect-axioms` does
(`Lean.CollectAxioms.handleRequest`, whose walk is private to Lean). The walk is Lean 4.38's
`Lean.CollectAxioms.collect` (src/Lean/Util/CollectAxioms.lean, Apache 2.0, Leonardo de Moura and
Lean contributors), copied without its `localOnly` option, which `collectAxioms` does not use: each
declaration gets what `collectAxioms` gives it, sorted by `Name.lt`.
-/

namespace TrustExtractor.Axioms

open Lean

/-- What the walk found for a constant, as Lean's `CollectedAxioms`: the axioms in the loaded part
of its dependencies, and the imported constants it depends on whose bodies are not loaded, both
sorted. -/
structure Found where
  axioms : Array Name := #[]
  unresolved : Array Name := #[]
  deriving Inhabited

/-- As Lean's `CollectAxioms.State`. -/
structure State where
  /-- Cache mapping constants to their final dependencies. -/
  seen : NameMap Found := {}
  /-- Axioms accumulated for the constant being processed. -/
  axioms : NameSet := {}
  /-- Constants without loaded body accumulated for the constant being processed. -/
  unresolved : NameSet := {}
  /-- Visit index of each constant on `stack`. -/
  index : NameMap Nat := {}
  /-- Visited constants whose dependency cycle has not been completed yet, in visit order. -/
  stack : Array Name := #[]
  /-- Lowest index of a constant on `stack` reached from the current constant. -/
  lowlink : Nat := 0

abbrev M := ReaderT Environment (StateM State)

private def insertArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

/-- Lean 4.38's `CollectAxioms.collect`: collects the axioms reachable from `c`, caching the result
of each constant in `State.seen`. Dependency cycles (an inductive type and its constructors) are
handled as in Tarjan's strongly connected components algorithm. -/
partial def collect (c : Name) : M Unit := do
  let env ← read
  let s ← get
  if let some r := s.seen.find? c then
    modify fun s => { s with
      axioms := insertArray s.axioms r.axioms
      unresolved := insertArray s.unresolved r.unresolved }
    return
  if let some i := s.index.find? c then
    modify fun s => { s with lowlink := min s.lowlink i }
    return
  let savedAxioms := s.axioms
  let savedUnresolved := s.unresolved
  let savedLowlink := s.lowlink
  let idx := s.stack.size
  modify fun s => { s with
    axioms := {}, unresolved := {}, lowlink := idx
    index := s.index.insert c idx, stack := s.stack.push c }
  let collectExpr (e : Expr) : M Unit := e.getUsedConstants.forM collect
  match env.checked.get.find? c with
  | some (.axiomInfo v) =>
      if (env.getModuleIdxFor? c).isSome && !(getOriginalConstKind? env c matches some .axiom) then
        modify fun s => { s with unresolved := s.unresolved.insert c }
      else
        modify fun s => { s with axioms := s.axioms.insert c }
      collectExpr v.type
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM collect
  | none => pure ()
  let s ← get
  let result : Found := {
    axioms := s.axioms.toArray.qsort Name.lt
    unresolved := s.unresolved.toArray.qsort Name.lt }
  if s.lowlink == idx then
    let members := s.stack.extract idx
    modify fun s => { s with
      seen := members.foldl (init := s.seen) (·.insert · result)
      index := members.foldl (init := s.index) (·.erase ·)
      stack := s.stack.shrink idx }
  modify fun s => { s with
    axioms := insertArray savedAxioms result.axioms
    unresolved := insertArray savedUnresolved result.unresolved
    lowlink := min savedLowlink s.lowlink }

/-- The axioms each of `names` depends on, transitively, sorted by `Name.lt`: what
`collectAxioms name` gives (its default `onUnresolved := .error`), with one cache for all of them.
Throws `collectAxioms`'s error for the first of `names` that depends on an imported declaration
whose body is not loaded (none does when the modules are imported with their private data, as the
extractor imports them). -/
def collectMany (env : Environment) (names : Array Name) : IO (Array (Name × Array Name)) := do
  let env := env.setExporting false
  let found := (names.mapM fun n => do
    collect n
    let some r := (← get).seen.find? n | panic! s!"collectMany: '{n}' not in seen after collect"
    return r).run env |>.run' {}
  for n in names, r in found do
    unless r.unresolved.isEmpty do
      let shown := r.unresolved[:5].toArray.toList
      let more := if r.unresolved.size > 5 then s!" and {r.unresolved.size - 5} more" else ""
      throw <| .userError s!"cannot collect the axioms of '{n}': it depends on imported \
        declarations whose bodies are not loaded, {shown}{more}"
  return (names.zip found).map fun (n, r) => (n, r.axioms)

end TrustExtractor.Axioms
