import Synergetics
import Fuller.Counts
import Fuller.Volumes
import Lean.Util.CollectAxioms

/-!
Audit all project theorems, including private helpers and their transitive
dependencies. Executable compiler artifacts are outside the proof roots.
The command fails for any axiom outside the three standard logical axioms
listed below. The dependency traversal shares work between roots.
-/

open Lean Elab Command

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/synergetics, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file) and Examples, which is not in any library target.
  let src : System.FilePath := "parts/synergetics"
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
  let mut modules : NameSet := {}
  for (name, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    if (`Synergetics).isPrefixOf modName || (`Fuller).isPrefixOf modName then
      roots := roots.push name
      modules := modules.insert modName
  if roots.isEmpty then throwError "No project declarations found"
  let (_, state) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let bad := state.axioms.filter fun a => !allowed.contains a
  unless bad.isEmpty do
    throwError "Unexpected axiom dependencies {bad}"
  logInfo m!"Checked {roots.size} theorem declarations across {modules.toList.length} project modules."
  logInfo m!"Axiom dependencies {state.axioms}"


-- Check the public theorem index against the actual imported environment.
run_cmd do
  let env ← getEnv
  let table := (<- IO.FS.readFile "parts/synergetics/ledger/Theorems.tsv").replace "\r\n" "\n"
  let lines := table.splitOn "\n"
  unless lines.headD "" == "theorem\tfile\tline" do
    throwError "Unexpected header in ledger/Theorems.tsv: {lines.headD ""}"
  let entries := (lines.drop 1).filter (fun row => row != "")
  -- The distinct name count is pinned: an emptied or truncated ledger fails here.
  let distinct := (entries.map fun row => (row.splitOn "\t").headD "").eraseDups.length
  unless distinct == 1373 do throwError "Expected 1373 distinct ledger names, found {distinct}"
  let mut missed : Array String := #[]
  for row in entries do
    let n := ((row.splitOn "\t").headD "")
    if !(env.find? n.toName matches some (.thmInfo _)) then
      missed := missed.push n
  unless missed.isEmpty do throwError "Missing public theorems {missed}"
  logInfo m!"Checked all {entries.length} names in ledger/Theorems.tsv."
