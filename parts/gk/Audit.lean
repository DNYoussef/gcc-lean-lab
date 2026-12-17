import GKResearchLab
import Lean.Util.CollectAxioms

/-! Fail the build if any safe kernel declaration in a toolkit module depends on an
unapproved axiom, including the placeholder axiom. Checks private helpers,
instances and safe generated constants as well as the public interface. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/gk, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file) and Examples, which is not in any library target.
  let src : System.FilePath := "parts/gk"
  let excluded : List Name := [`Audit, `Examples]
  let mut onDisk : Array Name := #[]
  for p in <- src.walkDir do
    if p.extension == some "lean" then
      let m <- moduleNameOfFileName p (some src)
      unless excluded.contains m do onDisk := onDisk.push m
  if onDisk.isEmpty then throwError "No source files found under {src}"
  let tops := onDisk.map (fun m => m.getRoot)
  let inEnv := env.header.moduleNames.filter (fun m => tops.contains m.getRoot)
  for m in onDisk do
    unless inEnv.contains m do throwError "{m} is on disk under {src} but not imported"
  for m in inEnv do
    unless onDisk.contains m do throwError "{m} is imported but has no file under {src}"
  -- Check every stored copy of every constant in every loaded module that is not from a
  -- package. Lean merges equal-typed theorems of two modules into one constant, so a walk
  -- by name can follow the clean copy and miss a sorry in the other, or in its helpers.
  let packages := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq,
    `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient, `Cli]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless packages.contains mod.getRoot do
      for ci in data.constants do
        for c in ci.getUsedConstantsAsSet do
          if env.find? c matches some (.axiomInfo _) then
            unless [``propext, ``Classical.choice, ``Quot.sound].contains c do
              throwError "{ci.name} in {mod} uses axiom {c}"
  let mut roots : Array Name := #[]
  let mut modules := 0
  let mut sourceNames : NameSet := {}
  let mut thms := 0
  let mut other := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`GKResearchLab).isPrefixOf modName || (`GKRelatives).isPrefixOf modName || (`GrossmanKatz).isPrefixOf modName ||
      modName == `GKLogMetric || modName == `GKResearchBridges then
      modules := modules + 1
      for ci in md.constants do
        if ci.isUnsafe && !ci.name.isInternal then throwError "Unsafe declaration {ci.name}"
        if ci.isUnsafe then continue
        roots := roots.push ci.name
        if ci.isAxiom then throwError "Project axiom {ci.name}"
  let index := (<- IO.FS.readFile "parts/gk/docs/LabAll.tsv").replace "\r\n" "\n"
  if index.contains '\r' then throwError "Stray carriage return in parts/gk/docs/LabAll.tsv"
  let lines := index.splitOn "\n"
  unless lines.headD "" == "module\tline\tkind\tname" do
    throwError "Unexpected header in parts/gk/docs/LabAll.tsv: {lines.headD ""}"
  for line in lines.drop 1 do
    if line.isEmpty then continue
    let [mod, _, kind, id] := line.splitOn "\t" | throwError "Malformed index row {line}"
    let n := id.toName
    if sourceNames.contains n then throwError "Duplicate source entry {n}"
    sourceNames := sourceNames.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let some mi := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    unless env.header.moduleNames[mi.toNat]! == mod.toName do
      throwError "Incorrect index module for {n}"
    if kind == "theorem" || kind == "lemma" then
      unless ci matches .thmInfo _ do throwError "Expected theorem {n}"
      thms := thms + 1
    else
      if ci matches .thmInfo _ then throwError "Unexpected theorem {n}"
      other := other + 1
  if roots.isEmpty then throwError "No project declarations were imported"
  -- The index row count is pinned: an emptied or truncated index fails here.
  unless thms + other == 1829 do throwError "Expected 1829 index entries, found {thms + other}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Audited {roots.size} safe kernel declarations from {modules} project modules."
  logInfo m!"Checked {thms} named theorems and {other} other public entries against the source index."
  logInfo m!"Transitive axiom dependencies {state.axioms}"
