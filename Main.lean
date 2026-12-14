import TrustExtractor

open Lean TrustExtractor

def usage : String := "\
trust-extract: extract an S2 dataset (ltb-dataset/2) from a compiled Lean project.

Run inside the project, under `lake env`:

  lake env trust-extract extract --root <Prefix> [options]
  trust-extract version

Options for `extract`:
  --root <Prefix>      root module prefix of the project (required), e.g. TauCeti. Repeatable:
                       the project is then the modules under any of the roots, a root of a
                       dependency included, e.g. --root LMLExplore --root LeanMachineLearning. A
                       root found in none of the --src-dir is looked for in the workspace's
                       packages
  --out <dir>          output directory (default: dataset)
  --src-dir <dir>      where the project's sources are (repeatable; default: .)
  --module <Module>    import this module instead of discovering them (repeatable)
  --repo <owner/name>  the project's repository, recorded in meta.json
  --commit <sha>       the project's commit (default: git rev-parse HEAD)
  --package <name>     the package label of the first root (default: its Lake package name,
                       from lake-manifest.json; without one, the root prefix)
  --parts <n>          split the work into n parts from the start (default: 1). A part that
                       cannot import its modules, typically because the process runs out of
                       memory mappings (vm.max_map_count), is split in two and retried
  --jobs <n>           run up to n parts at once (default: 1)
  --only-part <i>      run only the i-th of the parts --parts starts with (0-based), and write it
                       into --parts-out instead of writing the dataset: to run each part on a
                       machine of its own. Split in two, it is written as its halves
  --parts-out <dir>    where --only-part writes its parts: part-<label>.json, the label being
                       the part's index then a or b per halving (3, or 3a and 3b)
  --merge-parts <dir>  write the dataset from the parts in <dir> and its subdirectories, written
                       by --only-part for every part, with the same options otherwise: the
                       dataset extract writes, byte for byte. Fails unless they are those parts,
                       each extracted by this release with these options. Imports nothing: run
                       it in a checkout of the project (<dir> outside it), built or not, without
                       lake env. A root that is a dependency's is the exception: its modules
                       are those built, so merge where they are built as for the parts
  --no-term            skip the `term` notion, which walks every proof term
  --no-axioms          skip the axioms facet
  --restored <Module>  add the bridge.restored facet: each declaration's meaning hash with the
                       definitions the bridges of <Module> (mathlib-bridges') prove equal, and the
                       structures they prove to correspond, keeping their old hashes; every part
                       imports <Module> too (repeatable)
  --no-statements      skip the statement facet (each statement taken apart and pretty-printed)
  --no-refs            in the statement facet, do not record which constant each identifier names
  --no-signatures      skip the signature facet (every node's signature, for hovers)
  --no-upstream-docs   give docstrings for the project's declarations only
  --upstream-closure <statement|meaning|term>
                       follow dependencies past the project along this notion (`term`: what a
                       definition's value mentions, the lemmas its proofs call included, as trust
                       draws it). Every upstream declaration reached becomes a node, with edges of
                       its own in `upstream-<notion>` files; the statement facet covers the ones
                       that are not proofs
  --skip-module <Module>
                       do not extract this module, typically because it does not build at this
                       commit; every module importing it is skipped too (repeatable). The
                       dataset lists the skipped modules in meta.json (`library.unavailable`)
  --skip-modules-file <file>
                       the same, one module per line, e.g. the failures Lake reports:
                         lake build --no-build 2>&1 | sed -n '/logged failures/,$s/^- //p'

Bridges (the old version of a declaration rebuilt in the new environment, for TrustAnnotations'
`bridge_import`): a driver computes the cone in rounds, on both versions' toolchains:

  lake env trust-extract bridge-closure --import <Module> --names <roots.json> [--proofs <thms.json>] --out <f>
  lake env trust-extract bridge-hashes  --import <Module> --names <names.json> --out <f>
  lake env trust-extract bridge-export  --import <Module> --names <cone.json> [--goals <goals.json>]
                                        --namespace <NS> --from-library <L> --from-commit <C> --out <f>
  lake env trust-extract bridge-restored --import <Module> --names <names.json> --out <f>
                       the named declarations' meaning hashes with the roots the environment's
                       bridges prove equal, or corresponding, keeping their old hashes (the
                       bridge.restored facet)

Check 2 of the suite's self-checks: Lean's kernel checks each project declaration against its
closure as a dataset records it, and names what the closure lacks:

  lake env trust-extract check --root <Prefix> --dataset <dir> [options]
  --notion <meaning|term>  the closures to check (default: meaning, proofs erased). `term` checks
                           every proof: optional, for small libraries (see the README)
  --module <Module>        import this module and check its declarations (repeatable; default:
                           the dataset's modules)
  --decl <Name>            check this declaration only (repeatable)
  --jobs <n>               run n checks at once, as threads (default: 1)
  --shard <k/n>            check every n-th declaration, from the k-th (0-based): to run a check
                           as n processes. Along `term` on a large library, prefer processes:
                           checking proofs in many threads of one process can use far more memory
  --heartbeats <n>         the kernel's limit per declaration, in thousands (default: none)
  --drop-edge <A> <B>      leave out the edge from A to B, to test the check (writes nothing)
  --no-write               do not write the facet check.kernel.<notion> into the dataset
  --strict                 exit with 1 if a declaration fails

Well-definedness (well-definedness.md): each use of a definition with a declared domain
(`@[domain]`), in the statements analyzed, checked against what is in scope where it sits. Writes
the facet `welldefined` into the dataset:

  lake env trust-extract welldefined --dataset <dir> [options]
  --module <Module>        import this module (repeatable; default: the dataset's modules). Import
                           a catalogue here to use its domains
  --decl <Name>            analyze this declaration too (repeatable)
  --decls-file <file>      the same, one name per line
  --theorems-in <Prefix>   analyze every theorem of the modules under this prefix (repeatable)
  --no-annotated           do not analyze the claims and specification theorems (by default, every
                           `@[claim]`, `@[specifies]` and characterization theorem)
  --no-definitions         do not analyze the bodies of the definitions with a declared domain
  --discharger <tactic>    a tactic to try on each obligation after the default ones (omega,
                           infer_instance, positivity, fun_prop, norm_num, simp_all), typically a
                           catalogue's own (repeatable)
  --no-default-dischargers only the dischargers given
  --heartbeats <n>         each discharger's budget, in the unit of maxHeartbeats (default: 10000)
  --jobs <n>               analyze n declarations at once, as threads (default: 1)
  --no-write               do not write the facet

Diagnostics:
  lake env trust-extract diagnose-import <private|server|exported> <Prefix | Module...>
"

partial def parseOpts (args : List String) (cfg : Config) (extra : List (String × String)) :
    Except String (Config × List (String × String)) :=
  match args with
  | [] => .ok (cfg, extra)
  | "--root" :: v :: rest => parseOpts rest { cfg with roots := cfg.roots.push v.toName } extra
  | "--out" :: v :: rest => parseOpts rest { cfg with out := v } extra
  | "--src-dir" :: v :: rest =>
    -- The first --src-dir replaces the default `.`; the others add to it (`.` itself included).
    let given := (extra.lookup "src-dir-given").isSome
    parseOpts rest { cfg with srcDirs := (if given then cfg.srcDirs else #[]).push (v : System.FilePath) }
      (if given then extra else ("src-dir-given", "") :: extra)
  | "--module" :: v :: rest => parseOpts rest { cfg with modules := cfg.modules.push v.toName } extra
  | "--repo" :: v :: rest => parseOpts rest { cfg with repo := v } extra
  | "--commit" :: v :: rest => parseOpts rest { cfg with commit := v } extra
  | "--package" :: v :: rest => parseOpts rest { cfg with project := v } extra
  | "--parts" :: v :: rest =>
    match v.toNat? with
    | some n => parseOpts rest { cfg with parts := n } extra
    | none => .error s!"--parts expects a number, got `{v}`"
  | "--no-axioms" :: rest => parseOpts rest { cfg with axioms := false } extra
  | "--restored" :: v :: rest => parseOpts rest { cfg with restored := cfg.restored.push v.toName } extra
  | "--no-statements" :: rest => parseOpts rest { cfg with statements := false } extra
  | "--no-refs" :: rest => parseOpts rest { cfg with refs := false } extra
  | "--no-signatures" :: rest => parseOpts rest { cfg with signatures := false } extra
  | "--no-upstream-docs" :: rest => parseOpts rest { cfg with upstreamDocs := false } extra
  | "--no-term" :: rest => parseOpts rest { cfg with term := false } extra
  | "--upstream-closure" :: v :: rest =>
    match followOfName? v with
    | some f => parseOpts rest { cfg with upstreamClosure := some f } extra
    | none => .error s!"--upstream-closure expects statement, meaning or term, got `{v}`"
  | "--jobs" :: v :: rest =>
    match v.toNat? with
    | some n => parseOpts rest { cfg with jobs := n } extra
    | none => .error s!"--jobs expects a number, got `{v}`"
  | "--skip-module" :: v :: rest => parseOpts rest { cfg with skip := cfg.skip.push v.toName } extra
  | "--skip-modules-file" :: v :: rest => parseOpts rest cfg (("skip-modules-file", v) :: extra)
  | "--modules-file" :: v :: rest => parseOpts rest cfg (("modules-file", v) :: extra)
  | "--part-out" :: v :: rest => parseOpts rest cfg (("part-out", v) :: extra)
  | "--only-part" :: v :: rest =>
    match v.toNat? with
    | some _ => parseOpts rest cfg (("only-part", v) :: extra)
    | none => .error s!"--only-part expects a number, got `{v}`"
  | "--parts-out" :: v :: rest => parseOpts rest cfg (("parts-out", v) :: extra)
  | "--merge-parts" :: v :: rest => parseOpts rest cfg (("merge-parts", v) :: extra)
  | a :: _ => .error s!"unknown argument `{a}`"

partial def parseCheck (args : List String) (cfg : Check.Config) (strict : Bool) :
    Except String (Check.Config × Bool) :=
  match args with
  | [] => .ok (cfg, strict)
  | "--root" :: v :: rest => parseCheck rest { cfg with roots := cfg.roots.push v.toName } strict
  | "--dataset" :: v :: rest => parseCheck rest { cfg with dataset := v } strict
  | "--notion" :: v :: rest => parseCheck rest { cfg with notion := v } strict
  | "--module" :: v :: rest => parseCheck rest { cfg with modules := cfg.modules.push v.toName } strict
  | "--decl" :: v :: rest => parseCheck rest { cfg with decls := cfg.decls.push v } strict
  | "--drop-edge" :: a :: b :: rest => parseCheck rest { cfg with dropEdges := cfg.dropEdges.push (a, b) } strict
  | "--no-write" :: rest => parseCheck rest { cfg with write := false } strict
  | "--strict" :: rest => parseCheck rest cfg true
  | "--jobs" :: v :: rest =>
    match v.toNat? with
    | some n => parseCheck rest { cfg with jobs := n } strict
    | none => .error s!"--jobs expects a number, got `{v}`"
  | "--shard" :: v :: rest =>
    match v.splitOn "/" with
    | [a, b] => match a.toNat?, b.toNat? with
      | some k, some n => if k < n then parseCheck rest { cfg with shard := (k, n) } strict
          else .error s!"--shard expects k/n with k < n, got `{v}`"
      | _, _ => .error s!"--shard expects k/n, got `{v}`"
    | _ => .error s!"--shard expects k/n, got `{v}`"
  | "--heartbeats" :: v :: rest =>
    match v.toNat? with
    | some n => parseCheck rest { cfg with heartbeats := n } strict
    | none => .error s!"--heartbeats expects a number, got `{v}`"
  | a :: _ => .error s!"unknown argument `{a}`"

partial def parseWellDefined (args : List String) (cfg : WellDefinedFacet.Config) :
    IO (Except String WellDefinedFacet.Config) :=
  match args with
  | [] => return .ok cfg
  | "--dataset" :: v :: rest => parseWellDefined rest { cfg with dataset := v }
  | "--module" :: v :: rest => parseWellDefined rest { cfg with modules := cfg.modules.push v.toName }
  | "--decl" :: v :: rest => parseWellDefined rest { cfg with decls := cfg.decls.push v.toName }
  | "--decls-file" :: v :: rest => do
    let names := ((← IO.FS.readFile v).splitOn "\n").map (·.trimAscii.toString)
      |>.filter (fun s => !s.isEmpty && !s.startsWith "#") |>.map (·.toName)
    parseWellDefined rest { cfg with decls := cfg.decls ++ names.toArray }
  | "--theorems-in" :: v :: rest =>
    parseWellDefined rest { cfg with theoremsIn := cfg.theoremsIn.push v.toName }
  | "--no-annotated" :: rest => parseWellDefined rest { cfg with annotated := false }
  | "--no-definitions" :: rest => parseWellDefined rest { cfg with definitions := false }
  | "--no-default-dischargers" :: rest =>
    parseWellDefined rest { cfg with defaultDischargers := false }
  | "--discharger" :: v :: rest =>
    parseWellDefined rest { cfg with dischargers := cfg.dischargers.push v }
  | "--heartbeats" :: v :: rest =>
    match v.toNat? with
    | some n => parseWellDefined rest { cfg with heartbeats := n }
    | none => return .error s!"--heartbeats expects a number, got `{v}`"
  | "--jobs" :: v :: rest =>
    match v.toNat? with
    | some n => parseWellDefined rest { cfg with jobs := n }
    | none => return .error s!"--jobs expects a number, got `{v}`"
  | "--no-write" :: rest => parseWellDefined rest { cfg with write := false }
  | a :: _ => return .error s!"unknown argument `{a}`"

partial def parseBridge (args : List String) (cfg : Bridge.Config) : Except String Bridge.Config :=
  match args with
  | [] => .ok cfg
  | "--import" :: v :: rest => parseBridge rest { cfg with imports := cfg.imports.push v.toName }
  | "--out" :: v :: rest => parseBridge rest { cfg with out := v }
  | "--names" :: v :: rest => parseBridge rest { cfg with names := some v }
  | "--proofs" :: v :: rest => parseBridge rest { cfg with proofs := some v }
  | "--goals" :: v :: rest => parseBridge rest { cfg with goals := some v }
  | "--namespace" :: v :: rest => parseBridge rest { cfg with ns := v }
  | "--from-library" :: v :: rest => parseBridge rest { cfg with fromLibrary := v }
  | "--from-commit" :: v :: rest => parseBridge rest { cfg with fromCommit := v }
  | a :: _ => .error s!"unknown argument `{a}`"

unsafe def main (args : List String) : IO UInt32 := do
  -- Imported modules' `initialize` declarations must run, so that their environment extensions
  -- (in particular `TrustAnnotations`') are registered and receive their imported entries.
  enableInitializersExecution
  match args with
  | "extract" :: rest =>
    match parseOpts rest { roots := #[] } [] with
    | .error e => IO.eprintln s!"{e}\n\n{usage}"; return 2
    | .ok (cfg, extra) =>
      if cfg.roots.isEmpty then
        IO.eprintln s!"--root is required\n\n{usage}"; return 2
      -- All the parts here, one of them only, or none: merging those run elsewhere.
      let mut run := extract
      match (extra.lookup "only-part").bind String.toNat?, extra.lookup "parts-out",
          extra.lookup "merge-parts" with
      | none, none, none => pure ()
      | some i, some dir, none => run := (extractChunk · i dir)
      | none, none, some dir => run := (mergeParts · dir)
      | _, _, _ =>
        IO.eprintln s!"--only-part and --parts-out go together, and not with --merge-parts\
          \n\n{usage}"
        return 2
      try
        let listed ← match extra.lookup "skip-modules-file" with
          | some f => pure (((← IO.FS.readFile f).splitOn "\n").map (·.trimAscii.toString)
              |>.filter (!·.isEmpty) |>.map (·.toName) |>.toArray)
          | none => pure #[]
        run { cfg with skip := cfg.skip ++ listed }
        return 0
      catch e =>
        IO.eprintln s!"error: {e}"; return 1
  | "extract-part" :: rest =>
    -- Internal: one part of an extraction, run in a child process by `extract`.
    match parseOpts rest { roots := #[] } [] with
    | .error e => IO.eprintln e; return 2
    | .ok (cfg, extra) =>
      let some modsFile := extra.lookup "modules-file" | IO.eprintln "--modules-file"; return 2
      let some out := extra.lookup "part-out" | IO.eprintln "--part-out"; return 2
      let mods := ((← IO.FS.readFile modsFile).splitOn "\n").filter (!·.isEmpty) |>.map (·.toName)
      try extractPart cfg mods.toArray out catch e =>
        IO.eprintln s!"error: {e}"; return 1
  | "check" :: rest =>
    match parseCheck rest { roots := #[] } false with
    | .error e => IO.eprintln s!"{e}\n\n{usage}"; return 2
    | .ok (cfg, strict) =>
      if cfg.roots.isEmpty then
        IO.eprintln s!"--root is required\n\n{usage}"; return 2
      try
        let failed ← Check.run cfg
        return if strict && failed > 0 then 1 else 0
      catch e =>
        IO.eprintln s!"error: {e}"; return 1
  | "welldefined" :: rest =>
    match ← parseWellDefined rest {} with
    | .error e => IO.eprintln s!"{e}\n\n{usage}"; return 2
    | .ok cfg =>
      try
        WellDefinedFacet.run cfg
        return 0
      catch e =>
        IO.eprintln s!"error: {e}"; return 1
  | "diagnose-import" :: level :: rest =>
    -- How many memory mappings importing costs, for `vm.max_map_count` problems. With a single
    -- prefix, imports every module under it.
    initSearchPath (← findSysroot)
    let lvl := match level with
      | "private" => OLeanLevel.private | "server" => .server | _ => .exported
    let mods ← match rest with
      | [root] => discoverModules #["."] root.toName
      | _ => pure (rest.toArray.map (·.toName))
    let count : IO Nat := return ((← IO.FS.readFile "/proc/self/maps").splitOn "\n").length
    let before ← count
    try
      let env ← importModules (mods.map ({ module := · })) {} (loadExts := true) (level := lvl)
      IO.println s!"{level}: {env.header.moduleNames.size} modules, mappings {before} → {← count}"
      return 0
    catch e =>
      IO.println s!"{level}: failed after {(← count) - before} new mappings: {e}"
      return 1
  | ["version"] =>
    IO.println s!"trust-extract {extractorVersion}, dataset spec {datasetSpec}, \
      meaning hash {MeaningGraph.Hash.Rule.meaning.name}, local hash {localHasherName}, \
      content hash {MeaningGraph.Hash.contentHasherName}, defaults hash \
      {MeaningGraph.Hash.defaultsHasherName}, Lean {Lean.versionString}"
    return 0
  | sub :: rest =>
    if sub ∈ ["bridge-closure", "bridge-hashes", "bridge-export", "bridge-restored"] then
      match parseBridge rest {} with
      | .error e => IO.eprintln s!"{e}\n\n{usage}"; return 2
      | .ok cfg =>
        if cfg.imports.isEmpty || cfg.names.isNone then
          IO.eprintln s!"--import and --names are required\n\n{usage}"; return 2
        try
          match sub with
          | "bridge-closure" => Bridge.closure cfg
          | "bridge-restored" => Restored.run cfg.imports cfg.names.get! cfg.out
          | "bridge-hashes" => Bridge.hashes cfg
          | _ => Bridge.exportCone cfg
          return 0
        catch e =>
          IO.eprintln s!"error: {e}"; return 1
    else
      IO.eprintln usage; return 2
  | _ => IO.eprintln usage; return 2
