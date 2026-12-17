import Kur
import Lean.Util.CollectAxioms
#print axioms Kur.original
#print axioms Kur.exclusion
#print axioms Kur.logExclusion
#print axioms Kur.exactSquare
#print axioms Kur.budget
#print axioms Kur.sync692
#print axioms Kur.sync686
#print axioms Kur.sync712
#print axioms Kur.sync708
#print axioms Kur.remaining
#print axioms Kur.centerOffsets
#print axioms Kur.checked
#print axioms Kur.tail
#check Kur.original
#check Kur.exclusion
#check Kur.logExclusion
#check Kur.exactSquare
#check Kur.budget
#check Kur.sync692
#check Kur.sync686
#check Kur.sync712
#check Kur.sync708
#check Kur.remaining
#print Kur.Around
#print Kur.Quarters
#print Kur.Dense
#print Kur.Sync
#print Kur.energy

/-! Fail unless every kernel constant of every Kur module is safe, declares no axiom,
and depends only on propext, Classical.choice and Quot.sound. The #print lines above
only display; this block is the gate. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/kuramoto, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file) and SourceReview, which declares nothing and only
  -- imports modules owned by the gk, crossmath and synergetics audits.
  let src : System.FilePath := "parts/kuramoto"
  let excluded : List Name := [`Audit, `SourceReview]
  let mut onDisk : Array Name := #[]
  for p in <- src.walkDir do
    if p.extension == some "lean" then
      let m <- moduleNameOfFileName p (some src)
      unless excluded.contains m do onDisk := onDisk.push m
  for line in <- IO.FS.lines (src / "SourceReview.lean") do
    unless line.isEmpty || line.splitOn " " matches ["import", _] do
      throwError "SourceReview must only import, found: {line}"
  if onDisk.isEmpty then throwError "No source files found under {src}"
  let tops := onDisk.map (fun m => m.getRoot)
  let inEnv := env.header.moduleNames.filter (fun m => tops.contains m.getRoot)
  for m in onDisk do
    unless inEnv.contains m do throwError "{m} is on disk under {src} but not imported"
  for m in inEnv do
    unless onDisk.contains m do throwError "{m} is imported but has no file under {src}"
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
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
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`Kur).isPrefixOf modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in {modName}"
        if ci.isUnsafe then throwError "Unsafe declaration {ci.name} in {modName}"
        roots := roots.push ci.name
  for r in roots do
    for a in <- liftCoreM (collectAxioms r) do
      unless ok.contains a do throwError "{r} depends on unexpected axiom {a}"
  logInfo m!"Kuramoto audit: {modules} modules, {roots.size} declarations, all axioms within propext/Classical.choice/Quot.sound"
