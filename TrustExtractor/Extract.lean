import MeaningGraph
import TrustAnnotations
import TrustExtractor.Util
import TrustExtractor.Axioms
import TrustExtractor.Restored
import TrustExtractor.Source
import TrustExtractor.Packages
import TrustExtractor.Statement

/-!
# Extraction: a compiled project to an S2 dataset

The dataset (spec `ltb-dataset/2`, see LeanTrustBuilders/specs) is a directory:

* `meta.json`: what produced the dataset, from what, and which edge files and facets it holds;
* `decls.jsonl`: one line per node — identity, kind, and the four hashes of the declaration key;
* `edges/<notion>.bin`: little-endian `int32` pairs `(source id, target id)`, one file per notion of
  dependency;
* `facets/<name>.jsonl`: everything else about declarations, one file per facet, keyed by name.

**Nodes** are the project's own declarations (those a person wrote, private ones included:
`MeaningGraph.isDeclaration`) and the upstream declarations their edges point to.
Upstream nodes have outgoing edges only with an upstream closure, in `upstream-<notion>` files.

**Notions of dependency** (MeaningGraph's `DeclDeps`, each the edges of one of its walks):

* `statement`: what the declaration's type mentions, proofs erased;
* `meaning`: what it means, proofs erased everywhere: its statement for a proof, its statement and
  value for a definition, its types and constructors for an inductive type. The meaning hash
  follows this graph, and coverage is computed over it;
* `term`: everything the kernel checked of it, proofs included. The content hash follows this
  graph;
* `source`: what its source needs besides: coercion instances and notation.

## Parts

Importing a large project in one process can exceed Linux's limit on memory mappings
(`vm.max_map_count`): every module maps several files. So the work is split into **parts**. A part
imports some of the project's modules (and, through them, whatever they import) and reports, for the
declarations of *those* modules only, their nodes, edges and facets, keyed by name. The dependencies
and hashes of a declaration depend only on what its module can see, so a declaration's data is the
same in every part that could compute it, and merging the parts gives the same dataset as a single
import. Nodes are ordered canonically (project nodes by module name, then by position in the module;
upstream nodes by name), so the dataset does not depend on how the work was split.

The parts can also run on different machines: `extractChunk` (`--only-part`) runs one of them and
keeps its files, and `mergeParts` (`--merge-parts`) merges files made that way into the dataset
`extract` would have written.
-/

namespace TrustExtractor

open Lean

/-- The dataset specification this extractor writes. -/
def datasetSpec : String := "ltb-dataset/2"

/-- This extractor's version. -/
def extractorVersion : String := "0.18.5"

/-- The name of the local hash, `MeaningGraph.Hash.Walk.localHash`, recorded in `meta.json`. Bump it
whenever that changes, since stored records compare against it. -/
def localHasherName : String := "ltb-local/4"

/-- What to extract, and where to. -/
structure Config where
  /-- The project's root module prefixes, e.g. `TauCeti`. With several, the project is the modules
  under any of them, which may belong to several packages of the workspace: a project and the
  dependencies it is extracted together with. -/
  roots : Array Name
  /-- Directories to look for the project's sources in. A root that none of them has is looked for
  in the directories of the workspace's packages. -/
  srcDirs : Array System.FilePath := #["."]
  /-- Modules to import. Empty means every module under `srcDirs` with a root prefix. -/
  modules : Array Name := #[]
  /-- The directory the dataset is written to. -/
  out : System.FilePath := "dataset"
  /-- The project's repository, e.g. `TauCetiProject/TauCeti`, recorded in `meta.json`. -/
  repo : String := ""
  /-- The project's commit. Empty means `git rev-parse HEAD` in the working directory. -/
  commit : String := ""
  /-- The package label of the project's first root. Empty means its Lake package name. -/
  project : String := ""
  /-- Whether to compute the `axioms` facet. -/
  axioms : Bool := true
  /-- The modules holding bridges (mathlib-bridges'): every part imports them too, and the
  `bridge.restored` facet is computed from their bridges. Empty: no facet. -/
  restored : Array Name := #[]
  /-- The number of parts to start with; a part that runs out of memory mappings is split. -/
  parts : Nat := 1
  /-- How many parts to run at once. -/
  jobs : Nat := 1
  /-- Whether to compute the `term` notion, which walks every proof term. -/
  term : Bool := true
  /-- Modules not to extract, typically because they do not build at this commit. The modules
  that import them, directly or not, are not extracted either. -/
  skip : Array Name := #[]
  /-- Whether to compute the `statement` facet (each statement taken apart, pretty-printed). -/
  statements : Bool := true
  /-- Whether the `statement` facet records which constant each identifier stands for (`refs`). -/
  refs : Bool := true
  /-- Whether to compute the `signature` facet, for every node. -/
  signatures : Bool := true
  /-- Whether the `docstring` facet covers upstream nodes too, not only the project's. -/
  upstreamDocs : Bool := true
  /-- Follow dependencies past the project, along this notion: the upstream declarations reached
  become nodes with edges of their own (`upstream-<notion>`). None stops at the project. -/
  upstreamClosure : Option MeaningGraph.Follow := none

/-- The kind of a declaration, as recorded in `decls.jsonl`. -/
def kindOf (env : Environment) (name : Name) (info : ConstantInfo) : String :=
  if Meta.isInstanceCore env name then "instance"
  else if isClass env name then "class"
  else match info with
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .inductInfo _ => if isStructure env name then "structure" else "inductive"
    | .defnInfo _ => "definition"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .quotInfo _ => "quotient"

/-- Every module under `dir` (a directory for the module prefix `pref`). -/
partial def discoverUnder (dir : System.FilePath) (pref : Name) : IO (Array Name) := do
  let mut acc := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      acc := acc ++ (← discoverUnder entry.path (pref.str entry.fileName))
    else if entry.fileName.endsWith ".lean" then
      acc := acc.push (pref.str (entry.fileName.dropEnd 5).toString)
  return acc

/-- Whether the module `m` is under one of the root prefixes `roots`. -/
def inRoots (roots : Array Name) (m : Name) : Bool := roots.any (MeaningGraph.hasPrefixName m ·)

/-- Whether one of `dirs` has the sources of the root prefix `root`: its module or its directory. -/
def hasRoot (dirs : Array System.FilePath) (root : Name) : IO Bool :=
  dirs.anyM fun d => do
    return (← (d / modulePath root).pathExists) ||
      (← (d / System.mkFilePath (root.components.map toString)).isDir)

/-- `srcDirs`, with the directory of the workspace package that has a root's sources added when none
of `srcDirs` does: a root of a dependency (`--root LeanMachineLearning` in a project that requires
it) needs no `--src-dir`. -/
def withRootDirs (srcDirs : Array System.FilePath) (roots : Array Name) : IO (Array System.FilePath) := do
  let ws ← readWorkspace
  let mut dirs := srcDirs
  for r in roots do
    if ← hasRoot dirs r then continue
    for (_, p) in ws.packages do
      if ← hasRoot #[p] r then
        dirs := dirs.push p
        break
  return dirs

/-- The project's modules: the root module if it has a file, and every module under the root's
directory, sorted so that the dataset does not depend on the order the file system lists them. -/
def discoverModules (srcDirs : Array System.FilePath) (root : Name) : IO (Array Name) := do
  let mut mods : Array Name := #[]
  for dir in srcDirs do
    if ← (dir / modulePath root).pathExists then mods := mods.push root
    let rootDir := dir / System.mkFilePath (root.components.map toString)
    if ← rootDir.isDir then mods := mods ++ (← discoverUnder rootDir root)
  return (mods.qsort (·.toString < ·.toString)).toList.eraseDups.toArray

/-- The modules among `mods` that are in `skip` or import one of them, directly or not, sorted.
A module that does not build takes down every module importing it, and Lake's report of failed
targets names only the modules that failed, not those it did not try. Imports are read from the
source headers, without importing anything. -/
def withImporters (srcDirs : Array System.FilePath) (mods : Array Name) (skip : Array Name) :
    IO (Array Name) := do
  let mut importers : Std.HashMap Name (Array Name) := {}
  for m in mods do
    let some path ← findSource? srcDirs m | continue
    let header ← parseImports' (← IO.FS.readFile path) path.toString
    for i in header.imports do
      importers := importers.insert i.module ((importers.getD i.module #[]).push m)
  let known : Std.HashSet Name := mods.foldl (·.insert ·) {}
  let mut out : Std.HashSet Name := {}
  let mut todo := skip
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if out.contains m then continue
    out := out.insert m
    todo := todo ++ importers.getD m #[]
  return out.toArray.filter known.contains |>.qsort (·.toString < ·.toString)

/-! ## One part -/

/-- A node, as a part reports it. -/
structure NodeInfo where
  name : Name
  module : Name
  /-- Position of the declaration in its module's constant table: the canonical order of project
  nodes within a module. -/
  pos : Nat
  package : String
  project : Bool
  kind : String
  isProp : Bool
  meaning : Option String
  content : Option String
  localHash : String
  /-- The defaults hash (`ltb-defaults/1`): which tactics fill its data arguments. -/
  defaults : Option String := none
deriving Inhabited

def NodeInfo.asJson (n : NodeInfo) : Json :=
  Json.mkObj [("name", toJson n.name.toString), ("module", toJson n.module.toString),
    ("pos", toJson n.pos), ("package", toJson n.package), ("project", toJson n.project),
    ("kind", toJson n.kind), ("isProp", toJson n.isProp), ("meaning", toJson n.meaning),
    ("content", toJson n.content), ("local", toJson n.localHash), ("defaults", toJson n.defaults)]

def NodeInfo.ofJson (j : Json) : Except String NodeInfo := do
  return { name := (← j.getObjValAs? String "name").toName
           module := (← j.getObjValAs? String "module").toName
           pos := ← j.getObjValAs? Nat "pos", package := ← j.getObjValAs? String "package"
           project := ← j.getObjValAs? Bool "project", kind := ← j.getObjValAs? String "kind"
           isProp := ← j.getObjValAs? Bool "isProp"
           meaning := (j.getObjValAs? String "meaning").toOption
           content := (j.getObjValAs? String "content").toOption
           localHash := ← j.getObjValAs? String "local"
           defaults := (j.getObjValAs? String "defaults").toOption }

/-- The notions of dependency, in the order their edge files are written. -/
def notionNames : Array String := #["statement", "meaning", "term", "source"]

/-- A notion's name on the command line and in `meta.json`. -/
def followName : MeaningGraph.Follow → String
  | .statement => "statement"
  | .meaning => "meaning"
  | .term => "term"

def followOfName? : String → Option MeaningGraph.Follow
  | "statement" => some .statement
  | "meaning" => some .meaning
  | "term" => some .term
  | _ => none

def notionDescription : String → String
  | "statement" => "the declarations the declaration's type mentions, proofs erased, looking through \
      helpers (rule ltb-meaning/2)"
  | "meaning" => "what the declaration means, under the rule ltb-meaning/2: the declarations its \
      content mentions, proofs erased everywhere, looking through helpers. A proof's content is its \
      statement; a definition's, its statement and value; an inductive type's, its type and \
      constructors. The closure over these edges is what coverage is computed over, and what the \
      meaning hash covers"
  | "term" => "the type and the whole value, proofs included, restricted to targets that are nodes"
  | "source" => "what the declaration's source needs that its elaborated term does not mention: \
      the coercion instances it relies on, and for a notation what it expands to"
  | _ => ""

/-- A facet's description in `meta.json`. -/
structure FacetInfo where
  name : String
  schema : String
  description : String
deriving Inhabited

/-- A facet description. -/
def facetInfo (name schema description : String) : FacetInfo := { name, schema, description }

/-- What one part reports. Everything is keyed by name, so parts can be merged. -/
structure Part where
  /-- Nodes: the project declarations of the requested modules, and every constant their
  statement and data edges point to. -/
  nodes : Array NodeInfo
  /-- The project declarations this part is authoritative for. -/
  owned : Array Name
  /-- For each owned declaration, its targets under each notion (in `notionNames` order). -/
  edges : Array (Name × Array (Array Name))
  /-- For each upstream declaration the closure reached, its targets under each notion. -/
  upstreamEdges : Array (Name × Array (Array Name)) := #[]
  /-- Facet rows, by facet name. -/
  facets : Array (FacetInfo × Array Json)
  /-- The number of modules the part imported. -/
  imported : Nat
  /-- The requested project modules: name, source path, imports and module docstrings. -/
  modules : Array Json := #[]
  /-- Every package the part imported: its name, its modules, and the packages it imports from. -/
  packages : Array (String × Array String × Array String) := #[]
deriving Inhabited

def Part.asJson (p : Part) : Json :=
  Json.mkObj [
    ("nodes", Json.arr (p.nodes.map NodeInfo.asJson)),
    ("owned", toJson (p.owned.map toString)),
    ("edges", Json.arr (p.edges.map fun (n, ts) =>
      Json.mkObj [("decl", toJson n.toString),
        ("targets", toJson (ts.map (·.map toString)))])),
    ("upstreamEdges", Json.arr (p.upstreamEdges.map fun (n, ts) =>
      Json.mkObj [("decl", toJson n.toString),
        ("targets", toJson (ts.map (·.map toString)))])),
    ("facets", Json.arr (p.facets.map fun (f, rows) =>
      Json.mkObj [("name", toJson f.name), ("schema", toJson f.schema),
        ("description", toJson f.description), ("rows", Json.arr rows)])),
    ("imported", toJson p.imported),
    ("modules", Json.arr p.modules),
    ("packages", Json.arr (p.packages.map fun (n, ms, rs) =>
      Json.mkObj [("name", toJson n), ("modules", toJson ms), ("requires", toJson rs)]))]

def Part.ofJson (j : Json) : Except String Part := do
  let nodes ← (← j.getObjValAs? (Array Json) "nodes").mapM NodeInfo.ofJson
  let owned := (← j.getObjValAs? (Array String) "owned").map (·.toName)
  let edgesOf (key : String) : Except String (Array (Name × Array (Array Name))) := do
    (← j.getObjValAs? (Array Json) key).mapM fun e => do
      let ts ← e.getObjValAs? (Array (Array String)) "targets"
      return ((← e.getObjValAs? String "decl").toName, ts.map (·.map (·.toName)))
  let edges ← edgesOf "edges"
  let upstreamEdges ← edgesOf "upstreamEdges"
  let facets ← (← j.getObjValAs? (Array Json) "facets").mapM fun f => do
    return ({ name := ← f.getObjValAs? String "name", schema := ← f.getObjValAs? String "schema"
              description := ← f.getObjValAs? String "description" },
            ← f.getObjValAs? (Array Json) "rows")
  let modules ← j.getObjValAs? (Array Json) "modules"
  let packages ← (← j.getObjValAs? (Array Json) "packages").mapM fun q => do
    return (← q.getObjValAs? String "name", ← q.getObjValAs? (Array String) "modules",
      ← q.getObjValAs? (Array String) "requires")
  return { nodes, owned, edges, upstreamEdges, facets, imported := ← j.getObjValAs? Nat "imported",
           modules, packages }

/-- `path` relative to the directory `cwd`, as the dataset records source paths. -/
def relativePath (cwd path : System.FilePath) : String :=
  let s := path.toString
  let c := cwd.toString ++ "/"
  if s.startsWith c then (s.drop c.length).toString
  else if s.startsWith "./" then (s.drop 2).toString else s

/-- A source file's path as the dataset records it: relative to the directory of the workspace
package it is in when it is a dependency's (its path in that package's repository), else relative to
the working directory. -/
def recordedPath (ws : Workspace) (cwd file : System.FilePath) : IO String := do
  let f := (← realPathOrSelf file).toString
  for (_, dir) in ws.packages do
    let d := dir.toString ++ "/"
    if f.startsWith d then return (f.drop d.length).toString
  return relativePath cwd file

/-- The module docstrings of `mod`, in source order, each as Markdown.

A Markdown module docstring is given as written. A Verso one (`set_option doc.verso true`) is not
among `getModuleDoc?`'s: Lean keeps those apart, as snippets (`getVersoModuleDoc?`), and each is
rendered to Markdown by Lean, as `findDocString?` renders a declaration's Verso docstring. A
snippet's sections carry their nesting level in the whole module, so a title is `# …` and a section
under it `## …`, as a Markdown module docstring writes them; like a Markdown one, it has no blank
lines around it. A module with Markdown docstrings only gets exactly what `getModuleDoc?` holds. -/
def moduleDocs (env : Environment) (mod : Name) : IO (Array String) := do
  let markdown := (getModuleDoc? env mod).getD #[]
  let verso := (getVersoModuleDoc? env mod).getD #[]
  if verso.isEmpty then return markdown.map (·.doc)
  let mut docs : Array (Position × String) := markdown.map fun d => (d.declarationRange.pos, d.doc)
  for snippet in verso do
    try
      let text ← Doc.runMarkdown env (Doc.MarkdownM.run' (Doc.ToMarkdown.toMarkdown snippet))
      docs := docs.push (snippet.declarationRange.pos, text.trimAscii.toString)
    catch e =>
      IO.eprintln s!"warning: a Verso module docstring of {mod} could not be rendered, and is left out: {e}"
  -- Both kinds in one module (the option set part-way through): in source order. The sort is stable.
  return (docs.insertionSort fun a b => a.1.lt b.1).map (·.2)

/-- Collects one part: imports `mods` and reports on the project declarations of those modules.
The caller must have run `enableInitializersExecution`, so that the imported modules' extensions
(among them `TrustAnnotations`') are registered and filled. -/
def collectPart (cfg : Config) (mods : Array Name) (project : String) (t0 : Nat) : IO Part := do
  initSearchPath (← findSysroot)
  progress t0 s!"importing {mods.size} modules"
  -- the bridges' modules too, which `bridge.restored` reads; their declarations are not the project's
  let imports := mods ++ cfg.restored.filter (!mods.contains ·)
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  progress t0 s!"imported {env.header.moduleNames.size} modules"
  let requested : Std.HashSet Name := mods.foldl (·.insert ·) {}

  let moduleOf (n : Name) : Name := (MeaningGraph.moduleNameOf env n).getD .anonymous

  -- The project declarations of the requested modules, in module order. Declarations are those a
  -- person wrote, private ones included (`MeaningGraph.isDeclaration`, the rule `ltb-meaning/2`).
  let ctx := MeaningGraph.Context.ofModules env (inRoots cfg.roots)
  progress t0 s!"dependency tables: {ctx.constants.size} project constants, {ctx.exposed.size} exposed"
  let mut positions : Std.HashMap Name Nat := {}
  let mut ownedInfos : Array (Name × ConstantInfo) := #[]
  for (name, mod, info) in ctx.constants do
    if requested.contains mod then
      positions := positions.insert name positions.size
      if ctx.exposed.contains name then ownedInfos := ownedInfos.push (name, info)
  let owned := ownedInfos.map (·.1)
  let ownedProp ← runMetaM env do
    ownedInfos.mapM fun (_, info) => do
      if info matches .thmInfo _ then return true
      try Meta.isProp info.type catch _ => return false

  -- The dependencies, from MeaningGraph's two walks under the rule (`MeaningGraph.Hash`):
  -- `statement` and `meaning` from the walk that erases proofs, whose hash is the meaning hash;
  -- `term` from the walk that keeps them, whose hash is the content hash. Each hash follows its
  -- graph. `source` is what the source needs besides: coercion instances and notation.
  let termWanted := cfg.term || cfg.upstreamClosure == some .term
  let (ownedDeps, ctx) ← runMetaM env (ctx.depsOf owned (term := termWanted))
  progress t0 s!"meaning walk: {ctx.meaningWalk.blocks.size} blocks{if ctx.meaningWalk.unresolved > 0 then s!", {ctx.meaningWalk.unresolved} unresolved" else ""}"
  let mut deps : Array (Name × Array (Array Name)) := #[]
  let mut sourceCache : MeaningGraph.Cache := {}
  for ((n, info), (_, d)) in ownedInfos.zip ownedDeps do
    let (src, cache) := ctx.sourceDeps sourceCache n info
    sourceCache := cache
    deps := deps.push (n, #[d.statement, d.meaning, if cfg.term then d.term else #[], src])
  progress t0 s!"dependencies of {deps.size} project declarations"

  -- Nodes: the owned declarations, and the targets of their statement, meaning and term edges, so
  -- that each graph reaches everything its hash covers. The upstream closure starts from the
  -- statement and meaning targets (and, when it follows `term`, from those of what is not a proof).
  let ownedSet : Std.HashSet Name := owned.foldl (·.insert ·) {}
  let mut others : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  for (((_, d), p), (_, dd)) in (deps.zip ownedProp).zip ownedDeps do
    let followed := if cfg.upstreamClosure == some .term && !p then dd.term else #[]
    for dep in d[0]! ++ d[1]! ++ followed do
      if !ownedSet.contains dep && !others.contains dep && env.contains dep then
        others := others.insert dep
        unless ctx.declModule.contains dep do roots := roots.push dep
    for dep in d[2]! do
      if !ownedSet.contains dep && env.contains dep then others := others.insert dep
  -- Past the project: the closure of those upstream targets, along the notion asked for
  -- (`Context.closure`). Each declaration reached is a node, with edges of its own.
  let mut ctx := ctx
  let mut upstreamEdges : Array (Name × Array (Array Name)) := #[]
  let mut reachedProp : Std.HashMap Name Bool := {}
  if let some follow := cfg.upstreamClosure then
    let (reached, c) ← runMetaM env
      ({ ctx with options := { ctx.options with boundary := .none } }.closure roots follow)
    ctx := c
    for r in reached do
      others := others.insert r.name
      reachedProp := reachedProp.insert r.name r.isProp
      upstreamEdges := upstreamEdges.push (r.name, #[r.deps.statement, r.deps.meaning, r.deps.term, #[]])
    progress t0 s!"upstream closure along {followName follow}: {reached.size} declarations"
  -- What the project's own annotations are about. A catalogue declares, in a module of its own,
  -- the domain of another library's definition (`attribute [domain (0 < x)] Real.log`): that
  -- definition is an upstream node, so that the annotation has a node to sit on, whether or not a
  -- declaration of the project mentions it.
  for h : i in [0:env.header.moduleNames.size] do
    if requested.contains env.header.moduleNames[i] then
      for e in TrustAnnotations.annotationExt.getModuleEntries env (show ModuleIdx from i) do
        if !ctx.declModule.contains e.decl && env.contains e.decl then others := others.insert e.decl
  let otherInfos := others.toArray.filterMap fun n => (env.find? n).map (n, ·)
  let otherProp ← runMetaM env do
    otherInfos.mapM fun (n, info) => do
      if let some p := reachedProp.get? n then return p
      if info matches .thmInfo _ then return true
      try Meta.isProp info.type catch _ => return false
  let infos := ownedInfos ++ otherInfos
  let isProp := ownedProp ++ otherProp
  let nodeNames := infos.map (·.1)
  -- Hashes: the rule's meaning, local and defaults hashes, and the content hash, the same Merkle
  -- hash from a second walk that keeps proofs (`ltb-content/1`).
  let walk ← runMetaM env (ctx.meaningWalk.visit nodeNames)
  let contentWalk ← runMetaM env (ctx.contentWalk.visit nodeNames)
  progress t0 s!"content walk: {contentWalk.blocks.size} blocks{if contentWalk.unresolved > 0 then s!", {contentWalk.unresolved} unresolved" else ""}"
  let mut localMemo : Std.HashMap (Name × Name) UInt64 := {}
  let search ← labelledSearchPath project
  let pkgCache ← IO.mkRef ({} : Std.HashMap Name String)
  let mut nodes : Array NodeInfo := #[]
  for h : i in [0:infos.size] do
    let (name, info) := infos[i]
    let mod := moduleOf name
    let (lh, memo) := walk.localHash name localMemo
    localMemo := memo
    nodes := nodes.push {
      name, module := mod, pos := positions.getD name 0
      package := ← packageOf search pkgCache mod
      project := (MeaningGraph.moduleNameOf env name).any (inRoots cfg.roots)
      kind := kindOf env name info, isProp := isProp[i]!
      meaning := (walk.meaning? name).map hex16
      content := (contentWalk.content? name).map hex16
      localHash := hex16 lh
      defaults := (walk.defaults? name).map hex16 }

  -- Edges, by name.
  let edges := deps
  let upstreamData : Array (Name × ConstantInfo × Bool) :=
    if cfg.upstreamClosure.isSome then
      (otherInfos.zip otherProp).filterMap fun ((n, i), p) =>
        if p || !reachedProp.contains n then none else some (n, i, p)
    else #[]

  -- Facets.
  let mut facets : Array (FacetInfo × Array Json) := #[]
  let mut docRows : Array Json := #[]
  for n in (if cfg.upstreamDocs then nodeNames else owned) do
    if let some doc ← findDocString? env n then
      docRows := docRows.push <| Json.mkObj [("decl", toJson n.toString), ("text", toJson doc)]
  facets := facets.push
    (facetInfo "docstring" "docstring/1" "the declaration's docstring, verbatim (project nodes, and \
      upstream nodes unless the extractor ran with --no-upstream-docs)", docRows)

  let ranges ← runCoreM env do
    owned.mapM fun n => return (n, ← findDeclarationRanges? n)
  let texts ← IO.mkRef ({} : Std.HashMap Name (Option (String × System.FilePath)))
  let cwd ← IO.currentDir
  let ws ← readWorkspace
  let mut srcRows : Array Json := #[]
  for (name, range?) in ranges do
    let some range := range? | continue
    let mod := moduleOf name
    let file? ← match (← texts.get).get? mod with
      | some f => pure f
      | none => do
        let f ← match ← findSource? cfg.srcDirs mod with
          | some p => pure (some ((← IO.FS.readFile p), p))
          | none => pure none
        texts.modify (·.insert mod f)
        pure f
    let some (text, path) := file? | continue
    let pos := text.toFileMap.ofPosition range.range.pos
    let relPath ← recordedPath ws cwd path
    let loc : SourceLoc := {
      path := relPath
      startLine := range.range.pos.line, startCol := range.range.charUtf16
      endLine := range.range.endPos.line, endCol := range.range.endCharUtf16
      keyword := keywordAt text pos }
    srcRows := srcRows.push (loc.asJson name)
  facets := facets.push (facetInfo "source" "source/1" "where the declaration is written: path relative to the project root, start and \
      end as [line, column] (lines 1-based, columns in UTF-16 code units, 0-based), and the \
      keyword it is written with", srcRows)
  progress t0 "docstring and source facets"

  if cfg.axioms then
    -- one walk for all of them: on Lean 4.38, `collectAxioms` walks each closure afresh (`Axioms`)
    let axioms ← Axioms.collectMany env owned
    let rows := axioms.map fun (n, axs) =>
      Json.mkObj [("decl", toJson n.toString),
        ("axioms", toJson ((axs.qsort (·.toString < ·.toString)).map (·.toString))),
        ("sorry", toJson (axs.contains ``sorryAx))]
    facets := facets.push (facetInfo "axioms" "axioms/1" "the axioms the declaration depends on, transitively, and whether `sorryAx` \
        is among them", rows)
    progress t0 "axioms facet"

  if !cfg.restored.isEmpty then
    let rs ← Restored.roots env
    -- a walk of its own: the context's has hashed what rests on the roots already
    let rows ← Restored.rows env (MeaningGraph.Hash.Walk.new env ctx.meaningWalk.rule) walk owned rs
    facets := facets.push (facetInfo "bridge.restored" "bridge.restored/1" "for each declaration resting \
        on a rewritten declaration whose old and new versions a bridge in the environment proves \
        equal (on Lean's standard axioms), its meaning hash with each such root keeping its old \
        hash, whether all those roots are definitionally equal (`defeq`), and the roots it rests on: \
        `{theorem, of, oldHash, defeq}`", rows)
    progress t0 s!"bridge.restored facet: {rs.size} bridged roots, {rows.size} declarations"

  if cfg.statements then
    let rows ← statementRows env
      ((ownedInfos.zip ownedProp).map (fun ((n, i), p) => (n, i, p)) ++ upstreamData) cfg.refs
    facets := facets.push (facetInfo "statement" "statement/1" "the declaration's statement taken \
        apart: its binders (name, pretty-printed type, role: type, variable, hypothesis or \
        instance), the conclusion under them, and for a definition its body, for a structure its \
        fields, for another inductive type its constructors; pretty-printed by Lean, `⋯` marking \
        what a bounded printer cut; with each text, `refs`: the span and name of each constant it \
        names, and with each binder the `head` constant of its type. Project nodes, and with an \
        upstream closure the upstream nodes it reached that are not proofs", rows)
    progress t0 "statement facet"
  if cfg.signatures then
    let rows ← signatureRows env nodeNames cfg.refs
    facets := facets.push (facetInfo "signature" "signature/1" "every node's signature as Lean prints \
        it (`name (x : α) … : β`, binders with their types), for hovers; with `refs`, as in the \
        statement facet; for a structure that extends others, `extends`: each parent's type, as \
        doc-gen4's header shows it", rows)
    progress t0 "signature facet"

  -- Annotations on any node. Several parts may report the same one; the merge keeps one copy.
  let nodeSet : Std.HashSet Name := nodeNames.foldl (·.insert ·) {}
  let entries := (TrustAnnotations.entries env).filter (nodeSet.contains ·.decl)
  let attrs := dedup (entries.map (·.attr))
  for attr in attrs do
    -- One row per declaration: an attribute may be applied to it more than once
    -- (`@[specifies f, specifies g]`).
    let ofAttr := entries.filter (·.attr == attr)
    let decls := dedup (ofAttr.map (·.decl))
    let rows := decls.map fun d => Json.mkObj [("decl", toJson d.toString),
      ("entries", Json.arr ((ofAttr.filter (·.decl == d)).map fun e =>
        (Json.parse e.payload).toOption.getD (toJson e.payload)))]
    facets := facets.push (facetInfo s!"annotation.{attr}" "annotation/2"
      s!"`@[{attr}]` annotations recorded in the TrustAnnotations extension: for each declaration, \
        the payload of each application, in order", rows)

  -- Modules: the requested project modules, with their imports and module docstrings.
  let mut moduleRows : Array Json := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | continue
    let imports := (env.header.moduleData[idx.toNat]!.imports.map (·.module.toString)).toList.eraseDups.toArray
    let docs ← moduleDocs env mod
    let path ← match ← findSource? cfg.srcDirs mod with
      | some p => recordedPath ws cwd p
      | none => pure ""
    moduleRows := moduleRows.push (Json.mkObj [("name", toJson mod.toString), ("path", toJson path),
      ("imports", toJson imports), ("doc", toJson docs)])

  -- Packages: every imported module's package, and which packages import from which.
  let modNames := env.header.moduleNames
  let mut pkgModules : Std.HashMap String (Array String) := {}
  let mut pkgRequires : Std.HashMap String (Std.HashSet String) := {}
  for h : i in [0:modNames.size] do
    let m := modNames[i]
    let pkg ← packageOf search pkgCache m
    pkgModules := pkgModules.insert pkg ((pkgModules.getD pkg #[]).push m.toString)
    for imp in env.header.moduleData[i]!.imports do
      let other ← packageOf search pkgCache imp.module
      if other != pkg then
        pkgRequires := pkgRequires.insert pkg ((pkgRequires.getD pkg {}).insert other)
  let packages := pkgModules.toArray.map fun (p, ms) =>
    (p, ms, ((pkgRequires.getD p {}).toArray.qsort (· < ·)))

  return { nodes, owned, edges, upstreamEdges, facets, imported := env.header.moduleNames.size,
           modules := moduleRows, packages }


/-! ## Merging parts into a dataset -/

/-- Merges parts and writes the dataset. -/
def writeDataset (cfg : Config) (parts : Array Part) (project : String)
    (unavailable : Array Name) (t0 : Nat) : IO Unit := do
  let commit ← if cfg.commit.isEmpty then
      pure ((← commandOutput? "git" #["rev-parse", "HEAD"]).getD "")
    else pure cfg.commit
  let dirty := !((← commandOutput? "git" #["status", "--porcelain"]).getD "").isEmpty
  -- The project's own pin: `Lean.versionString` drops the release-candidate suffix.
  let toolchain ← do
    let f : System.FilePath := "lean-toolchain"
    if ← f.pathExists then pure (← IO.FS.readFile f).trimAscii.toString
    else pure s!"leanprover/lean4:v{Lean.versionString}"

  -- Nodes: owned project nodes from the part that owns them; upstream nodes from any part.
  let mut owner : Std.HashMap Name NodeInfo := {}
  for p in parts do
    let ownedSet : Std.HashSet Name := p.owned.foldl (·.insert ·) {}
    for n in p.nodes do
      if ownedSet.contains n.name then owner := owner.insert n.name n
  let mut others : Std.HashMap Name NodeInfo := {}
  for p in parts do
    for n in p.nodes do
      if !owner.contains n.name && !others.contains n.name && !n.project then
        others := others.insert n.name n
  let projectNodes := owner.toArray.map (·.2) |>.qsort fun a b =>
    a.module.toString < b.module.toString || (a.module == b.module && a.pos < b.pos)
  let upstreamNodes := others.toArray.map (·.2) |>.qsort (·.name.toString < ·.name.toString)
  let nodes := projectNodes ++ upstreamNodes
  let ids : Std.HashMap Name Nat :=
    (Array.range nodes.size).foldl (fun m i => m.insert nodes[i]!.name i) {}
  progress t0 s!"{projectNodes.size} project nodes, {upstreamNodes.size} upstream nodes"

  IO.FS.createDirAll (cfg.out / "edges")
  IO.FS.createDirAll (cfg.out / "facets")

  let declLines := (Array.range nodes.size).map fun i =>
    let n := nodes[i]!
    let hs := Json.mkObj <|
      (match n.meaning with | some h => [("meaning", toJson h)] | none => []) ++
      (match n.content with | some h => [("content", toJson h)] | none => []) ++
      [("local", toJson n.localHash)] ++
      (match n.defaults with | some h => [("defaults", toJson h)] | none => [])
    Json.mkObj [("id", toJson i), ("name", toJson n.name.toString),
      ("module", toJson n.module.toString), ("package", toJson n.package),
      ("scope", toJson (if n.project then "project" else "upstream")), ("kind", toJson n.kind),
      ("isProp", toJson n.isProp), ("hashes", hs)]
  writeJsonl (cfg.out / "decls.jsonl") declLines

  -- Edges, in node order.
  let mut targets : Std.HashMap Name (Array (Array Name)) := {}
  for p in parts do
    for (n, ts) in p.edges do targets := targets.insert n ts
  let mut edgeEntries : Array Json := #[]
  for h : k in [0:notionNames.size] do
    let notion := notionNames[k]
    if notion == "term" && !cfg.term then continue
    let mut buf : ByteArray := .empty
    let mut count := 0
    for n in projectNodes do
      let some src := ids.get? n.name | continue
      let some ts := targets.get? n.name | continue
      for t in ts[k]! do
        if let some tgt := ids.get? t then
          buf := pushI32LE (pushI32LE buf src) tgt
          count := count + 1
    IO.FS.writeBinFile (cfg.out / "edges" / s!"{notion}.bin") buf
    edgeEntries := edgeEntries.push <| Json.mkObj [
      ("name", toJson notion), ("file", toJson s!"edges/{notion}.bin"),
      ("format", toJson "i32le-pairs"), ("count", toJson count),
      ("description", toJson (notionDescription notion))]

  -- Upstream edges, from the upstream nodes the closure reached.
  if let some follow := cfg.upstreamClosure then
    let mut upTargets : Std.HashMap Name (Array (Array Name)) := {}
    for p in parts do
      for (n, ts) in p.upstreamEdges do
        if !upTargets.contains n then upTargets := upTargets.insert n ts
    for h : k in [0:notionNames.size] do
      let notion := notionNames[k]
      if (notion == "term" && !cfg.term) || notion == "source" then continue
      let mut buf : ByteArray := .empty
      let mut count := 0
      for n in upstreamNodes do
        let some src := ids.get? n.name | continue
        let some ts := upTargets.get? n.name | continue
        for t in ts[k]! do
          if let some tgt := ids.get? t then
            buf := pushI32LE (pushI32LE buf src) tgt
            count := count + 1
      let name := s!"upstream-{notion}"
      IO.FS.writeBinFile (cfg.out / "edges" / s!"{name}.bin") buf
      edgeEntries := edgeEntries.push <| Json.mkObj [
        ("name", toJson name), ("file", toJson s!"edges/{name}.bin"),
        ("format", toJson "i32le-pairs"), ("count", toJson count),
        ("description", toJson (s!"{notionDescription notion}, from the upstream nodes the \
          closure along `{followName follow}` reached" ++
          (if notion == "term" then " that are not proofs" else "")))]

  -- Facets: rows merged by facet, in node order, one row per declaration.
  let mut facetMeta : Std.HashMap String FacetInfo := {}
  let mut facetRows : Std.HashMap String (Std.HashMap Name Json) := {}
  for p in parts do
    for (f, rows) in p.facets do
      facetMeta := facetMeta.insert f.name f
      let mut m := facetRows.getD f.name {}
      for r in rows do
        if let .ok d := r.getObjValAs? String "decl" then
          if !m.contains d.toName then m := m.insert d.toName r
      facetRows := facetRows.insert f.name m
  let facetOrder := ["docstring", "source", "axioms"]
  let names := facetMeta.toArray.map (·.1) |>.qsort fun a b =>
    let ia := facetOrder.idxOf a
    let ib := facetOrder.idxOf b
    ia < ib || (ia == ib && a < b)
  let mut facetEntries : Array Json := #[]
  for name in names do
    let some info := facetMeta.get? name | continue
    let rowsByDecl := facetRows.getD name {}
    let rows := nodes.filterMap (rowsByDecl.get? ·.name)
    let file := s!"facets/{name}.jsonl"
    writeJsonl (cfg.out / file) rows
    facetEntries := facetEntries.push <| Json.mkObj [("name", toJson name),
      ("file", toJson file), ("schema", toJson info.schema), ("count", toJson rows.size),
      ("description", toJson info.description)]

  -- Modules: one row per extracted project module, sorted by name.
  let mut moduleRows : Std.HashMap String Json := {}
  for p in parts do
    for m in p.modules do
      if let .ok n := m.getObjValAs? String "name" then
        if !moduleRows.contains n then moduleRows := moduleRows.insert n m
  let moduleList := (moduleRows.toArray.qsort (·.1 < ·.1)).map (·.2)
  writeJsonl (cfg.out / "modules.jsonl") moduleList

  -- Packages: the union of what the parts imported.
  let mut pkgModules : Std.HashMap String (Std.HashSet String) := {}
  let mut pkgRequires : Std.HashMap String (Std.HashSet String) := {}
  for p in parts do
    for (n, ms, rs) in p.packages do
      pkgModules := pkgModules.insert n (ms.foldl (·.insert ·) (pkgModules.getD n {}))
      pkgRequires := pkgRequires.insert n (rs.foldl (·.insert ·) (pkgRequires.getD n {}))
  -- The project's packages, each with its roots, and where each dependency comes from.
  let mut pkgRoots : Std.HashMap String (Array String) := {}
  for r in cfg.roots do
    if let some n := projectNodes.find? (MeaningGraph.hasPrefixName ·.module r) then
      pkgRoots := pkgRoots.insert n.package ((pkgRoots.getD n.package #[]).push r.toString)
  let ws ← readWorkspace
  let packagesJson := (pkgModules.toArray.qsort (·.1 < ·.1)).map fun (n, ms) =>
    let base := [("name", toJson n), ("modules", toJson ms.size),
      ("requires", toJson ((pkgRequires.getD n {}).toArray.qsort (· < ·)))]
    let proj := match pkgRoots.get? n with
      | some rs => [("project", toJson true), ("roots", toJson rs)]
      | none => []
    let origin := match ws.origins.get? n with
      | some (url, rev) => [("url", toJson url), ("rev", toJson rev)]
      | none => []
    Json.mkObj (base ++ proj ++ origin)

  let metaJson := Json.mkObj [
    ("spec", toJson datasetSpec),
    -- The number of parts the work was split into: besides the code and the extractor's version,
    -- the one thing a dataset can depend on (see the README).
    ("producer", Json.mkObj [("name", toJson "trust-extract"), ("version", toJson extractorVersion),
      ("parts", toJson parts.size)]),
    ("library", Json.mkObj [("root", toJson cfg.roots[0]!.toString), ("package", toJson project),
      ("repo", toJson cfg.repo), ("commit", toJson commit), ("dirty", toJson dirty),
      ("unavailable", toJson (unavailable.map toString))]),
    ("toolchain", toJson toolchain),
    ("lean", Json.mkObj [("version", toJson Lean.versionString), ("githash", toJson Lean.githash)]),
    ("hasher", Json.mkObj [("meaning", toJson MeaningGraph.Hash.Rule.meaning.name),
      ("local", toJson localHasherName),
      ("content", toJson MeaningGraph.Hash.contentHasherName),
      ("defaults", toJson MeaningGraph.Hash.defaultsHasherName)]),
    ("counts", Json.mkObj [("nodes", toJson nodes.size), ("project", toJson projectNodes.size),
      ("upstream", toJson upstreamNodes.size)]),
    ("modules", Json.mkObj [("file", toJson "modules.jsonl"), ("count", toJson moduleList.size)]),
    ("packages", Json.arr packagesJson),
    ("edges", toJson edgeEntries),
    ("facets", toJson facetEntries)]
  -- Only with an upstream closure: without one, `meta.json` is what it was before there was one.
  let metaJson := match cfg.upstreamClosure with
    | some f => metaJson.setObjVal! "upstreamClosure"
        (Json.mkObj [("follow", toJson (followName f)), ("display", toJson "declared")])
    | none => metaJson
  IO.FS.writeFile (cfg.out / "meta.json") (metaJson.pretty ++ "\n")
  progress t0 s!"wrote {cfg.out}"

/-! ## Driving the parts -/

/-- The exit code of `extract-part` when importing failed, typically because the process ran out
of memory mappings: the caller splits the part and retries. -/
def importFailedExit : UInt32 := 3

/-- The parts an extraction starts with, each with its index, and the modules it leaves out: the
modules found (or given), less those unbuilt or skipped and their importers (`unavailable`), cut
into at most `cfg.parts` runs of consecutive modules. Also the configuration with the source
directories of every root, as the parts need it. -/
def startingParts (cfg : Config) (t0 : Nat) :
    IO (Config × Array (Nat × Array Name) × Array Name) := do
  -- A root none of the source directories has is a dependency's: its sources are in its package's
  -- directory, and only the modules its dependents import are built.
  let depRoots ← cfg.roots.filterM fun r => return !(← hasRoot cfg.srcDirs r)
  let cfg := { cfg with srcDirs := ← withRootDirs cfg.srcDirs cfg.roots }
  let mut found := cfg.modules
  let mut unbuilt : Array Name := #[]
  if found.isEmpty then
    initSearchPath (← findSysroot)
    let sp ← searchPathRef.get
    for r in cfg.roots do
      let ms ← discoverModules cfg.srcDirs r
      if ms.isEmpty then
        throw <| IO.userError s!"no modules found under the prefix `{r}` in {cfg.srcDirs}"
      if depRoots.contains r then
        for m in ms do
          -- `findWithExt` finds the directory of the module's root, not the file itself.
          let built ← match ← sp.findWithExt "olean" m with
            | some f => f.pathExists
            | none => pure false
          if built then found := found.push m else unbuilt := unbuilt.push m
      else found := found ++ ms
    found := (found.qsort (·.toString < ·.toString)).toList.eraseDups.toArray
  if !unbuilt.isEmpty then
    progress t0 s!"{unbuilt.size} modules under a dependency's root are not built: not extracted"
  let unavailable ← if cfg.skip.isEmpty then pure #[] else withImporters cfg.srcDirs found cfg.skip
  let unavailable := (unavailable ++ unbuilt).qsort (·.toString < ·.toString)
  if !unavailable.isEmpty then
    progress t0 s!"not extracting {unavailable.size} modules: unbuilt, named with --skip-module, or importing those"
  let skipped : Std.HashSet Name := unavailable.foldl (·.insert ·) {}
  let mods := found.filter (!skipped.contains ·)
  let n := max 1 (min cfg.parts mods.size)
  let size := (mods.size + n - 1) / n
  let chunks := (Array.range n).map (fun i => (i, mods.extract (i * size) ((i + 1) * size)))
    |>.filter (!·.2.isEmpty)
  return (cfg, chunks, unavailable)

/-- The directory the children's module lists (and, in `extract`, their parts) are written to, next
to the dataset; removed once the parts are done. -/
def workDirOf (cfg : Config) : System.FilePath :=
  cfg.out.withFileName (cfg.out.fileName.getD "dataset" ++ ".parts")

/-- The two halves a part is split into when it cannot import its modules: its label followed by
`a`, then by `b`. -/
def halves (mods : Array Name) : Array Name × Array Name :=
  (mods.extract 0 (mods.size / 2), mods.extract (mods.size / 2) mods.size)

/-- The file a part is written to, in `dir`: `part-<label>.json`. A part's label is its index among
the parts the extraction starts with, then `a` or `b` for each time it was halved (`3`, `3a`,
`3ab`). -/
def partFile (dir : System.FilePath) (label : String) : System.FilePath :=
  dir / s!"part-{label}.json"

/-- The options of a part's extraction, as `extract-part` takes them. -/
def partOptions (cfg : Config) : Array String :=
  (if cfg.axioms then #[] else #["--no-axioms"]) ++
    cfg.restored.foldl (fun a m => a ++ #["--restored", m.toString]) #[] ++
    (if cfg.statements then #[] else #["--no-statements"]) ++
    (if cfg.refs then #[] else #["--no-refs"]) ++
    (if cfg.signatures then #[] else #["--no-signatures"]) ++
    (if cfg.upstreamDocs then #[] else #["--no-upstream-docs"]) ++
    (if cfg.term then #[] else #["--no-term"]) ++
    (match cfg.upstreamClosure with
      | some f => #["--upstream-closure", followName f]
      | none => #[])

/-- What extracted a part, as `extract-part` records it in the part's file: this release, on this
Lean, with these options. `mergeParts` merges only parts it would have extracted itself. -/
def partProducer (cfg : Config) : Json :=
  Json.mkObj [("version", toJson extractorVersion), ("lean", toJson Lean.githash),
    ("options", toJson (partOptions cfg))]

/-- Runs `extract-part` on `mods` in a child process, splitting and retrying on import failure.
Each part is written into `dir` (`partFile`); returns their files, in order. -/
partial def runPart (cfg : Config) (workDir dir : System.FilePath) (mods : Array Name)
    (label : String) (t0 : Nat) : IO (Array System.FilePath) := do
  let modsFile := workDir / s!"part-{label}.modules"
  let outFile := partFile dir label
  IO.FS.writeFile modsFile ("\n".intercalate (mods.toList.map toString))
  let srcArgs := cfg.srcDirs.foldl (fun a d => a ++ #["--src-dir", d.toString]) #[]
  let rootArgs := cfg.roots.foldl (fun a r => a ++ #["--root", r.toString]) #[]
  let args := #["extract-part"] ++ rootArgs ++ #["--modules-file", modsFile.toString,
      "--part-out", outFile.toString] ++ srcArgs ++ partOptions cfg
  progress t0 s!"part {label}: {mods.size} modules"
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args, stdin := .null }
  let code ← child.wait
  if code == 0 then
    IO.FS.removeFile modsFile
    return #[outFile]
  else if code == importFailedExit && mods.size > 1 then
    progress t0 s!"part {label} could not import its modules; splitting it"
    let (a, b) := halves mods
    return (← runPart cfg workDir dir a s!"{label}a" t0) ++
      (← runPart cfg workDir dir b s!"{label}b" t0)
  else
    throw <| IO.userError s!"part {label} failed (exit {code})"

/-- Reads a part's file. -/
def readPart (file : System.FilePath) : IO Part := do
  IO.ofExcept (Part.ofJson (← IO.ofExcept (Json.parse (← IO.FS.readFile file))))

/-- Extracts the dataset: runs the parts in child processes and merges them. -/
def extract (cfg : Config) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (cfg, chunks, unavailable) ← startingParts cfg t0
  let project ← projectLabel cfg.project cfg.roots[0]!
  let workDir := workDirOf cfg
  IO.FS.createDirAll workDir
  -- Up to `jobs` parts at a time, each in its own child process.
  let mut parts : Array Part := #[]
  let jobs := max 1 cfg.jobs
  for w in [0:(chunks.size + jobs - 1) / jobs] do
    let wave := chunks.extract (w * jobs) ((w + 1) * jobs)
    let tasks ← wave.mapM fun (i, chunk) => IO.asTask do
      (← runPart cfg workDir workDir chunk s!"{i}" t0).mapM fun file => do
        let part ← readPart file
        IO.FS.removeFile file
        return part
    for t in tasks do
      parts := parts ++ (← IO.ofExcept t.get)
  try IO.FS.removeDirAll workDir catch _ => pure ()
  writeDataset cfg parts project unavailable t0

/-- `extract --only-part i --parts-out dir`: runs the `i`-th of the parts `extract` starts with
(0-based), halving it as `extract` would if it cannot import its modules, and leaves its parts'
files in `dir` for `mergeParts`, instead of writing the dataset. -/
def extractChunk (cfg : Config) (i : Nat) (dir : System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (cfg, chunks, _) ← startingParts cfg t0
  let some (_, chunk) := chunks[i]?
    | throw <| IO.userError s!"--only-part {i}: with --parts {cfg.parts}, the \
        {chunks.foldl (· + ·.2.size) 0} modules to extract make {chunks.size} parts, numbered \
        from 0"
  let workDir := workDirOf cfg
  IO.FS.createDirAll dir
  -- The work directory is removed at the end, with whatever is in it.
  if ← workDir.pathExists then
    let (w, d) := ((← IO.FS.realPath workDir).toString, (← IO.FS.realPath dir).toString)
    if d == w || d.startsWith (w ++ "/") then
      throw <| IO.userError s!"--parts-out {dir} is in the work directory of --out {cfg.out}"
  IO.FS.createDirAll workDir
  let files ← runPart cfg workDir dir chunk s!"{i}" t0
  try IO.FS.removeDirAll workDir catch _ => pure ()
  progress t0 s!"wrote {", ".intercalate (files.map toString).toList}"

/-- The modules of the part labelled with the index `i` and the halvings `hs` (`ab` in `3ab`): the
`i`-th of `chunks`, halved as `runPart` halves it. `none` if no part has this label. -/
def partModules? (chunks : Array (Nat × Array Name)) (i : Nat) (hs : List Char) :
    Option (Array Name) := do
  let (_, mods) ← chunks[i]?
  hs.foldlM (init := mods) fun mods h =>
    if mods.size < 2 then none
    else if h == 'a' then some (halves mods).1
    else if h == 'b' then some (halves mods).2
    else none

/-- `extract --merge-parts dir`: writes the dataset from the part files in `dir` and its
subdirectories, written by `extract --only-part` for each part, instead of running the parts. With
the same options, it is the dataset `extract` writes, byte for byte: the parts are merged in the
same order. Fails unless the parts are those `extract` would have merged: each was extracted by this
release with these options (`partProducer`) and holds exactly the modules its label stands for
(`partModules?`), and together they hold each module to extract once. Imports nothing; only for
a root that is a dependency's does it look at what is built, as `startingParts` does. -/
def mergeParts (cfg : Config) (dir : System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (cfg, chunks, unavailable) ← startingParts cfg t0
  -- The part files, in the order `extract` merges its parts: by index, then halves first to last.
  let mut found : Array (Nat × List Char × System.FilePath) := #[]
  for file in ← dir.walkDir do
    let some name := file.fileName | continue
    unless name.startsWith "part-" && name.endsWith ".json" do continue
    let label := ((name.drop 5).dropEnd 5).toString.toList
    let digits := label.takeWhile Char.isDigit
    let some i := (String.ofList digits).toNat?
      | throw <| IO.userError s!"{file}: not a part's file (part-<label>.json)"
    found := found.push (i, label.drop digits.length, file)
  let files := found.qsort fun (i, a, _) (j, b, _) =>
    i < j || (i == j && String.ofList a < String.ofList b)
  let producer := partProducer cfg
  let mut parts : Array Part := #[]
  let mut seen : Std.HashMap String System.FilePath := {}
  for (i, hs, file) in files do
    let label := s!"{i}{String.ofList hs}"
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let made := (j.getObjVal? "producer").toOption.getD Json.null
    unless made == producer do
      throw <| IO.userError s!"{file} was extracted by {made.compress}, not {producer.compress}: \
        merge with the release and the options that extracted the parts"
    let part ← IO.ofExcept (Part.ofJson j)
    let mods := part.modules.filterMap (·.getObjValAs? String "name" |>.toOption)
    let some expected := partModules? chunks i hs
      | throw <| IO.userError s!"{file}: no part is labelled {label} when --parts {cfg.parts} cuts \
          these modules into {chunks.size}"
    let sorted (a : Array String) := a.qsort (· < ·)
    unless sorted mods == sorted (expected.map toString) do
      throw <| IO.userError s!"{file} does not hold the modules of part {label} (it holds \
        {mods.size}, the part {expected.size}): the parts were cut otherwise, with another --parts \
        or other modules skipped"
    for m in mods do
      if let some other := seen.get? m then
        throw <| IO.userError s!"the module {m} is in two part files, {other} and {file}"
      seen := seen.insert m file
    parts := parts.push part
  let missing := chunks.filter fun (_, mods) => mods.any (!seen.contains ·.toString)
  unless missing.isEmpty do
    throw <| IO.userError s!"{dir} lacks parts: no part file holds the modules of part(s) \
      {", ".intercalate (missing.map (toString ·.1)).toList} of {chunks.size} (extract \
      --only-part <i> writes part i)"
  progress t0 s!"merging {parts.size} parts from {dir}"
  writeDataset cfg parts (← projectLabel cfg.project cfg.roots[0]!) unavailable t0

/-- The `extract-part` subcommand: collects one part and writes it as JSON, with its producer
(`partProducer`). Exits with `importFailedExit` when importing fails, so that the caller splits the
part. -/
def extractPart (cfg : Config) (mods : Array Name) (out : System.FilePath) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let project ← projectLabel cfg.project cfg.roots[0]!
  let part? ← try
      pure (some (← collectPart cfg mods project t0))
    catch e =>
      if (toString e).startsWith "failed to read file" then
        IO.eprintln s!"import failed: {e}"
        pure none
      else throw e
  match part? with
  | none => return importFailedExit
  | some part =>
    IO.FS.writeFile out (part.asJson.setObjVal! "producer" (partProducer cfg)).compress
    return 0

end TrustExtractor
