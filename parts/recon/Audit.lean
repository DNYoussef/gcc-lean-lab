import Recon
import Lean.Util.CollectAxioms

/-! Axiom audit for the Reconstruction library (Recon and Bridge modules). Run with
`lake env lean parts/recon/Audit.lean`. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  -- Coverage: the project modules in this environment must be exactly the .lean files
  -- under parts/recon, so a dropped import or a file that nothing imports fails here.
  -- Excluded: Audit (this file).
  let src : System.FilePath := "parts/recon"
  let excluded : List Name := [`Audit]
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
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mine (m : Name) : Bool := (`Recon).isPrefixOf m || (`Bridge).isPrefixOf m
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
  let mut theorems := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if mine modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in {modName}"
        if ci.isUnsafe then throwError "Unsafe declaration {ci.name} in {modName}"
        roots := roots.push ci.name
        if ci matches .thmInfo _ then theorems := theorems + 1
  if theorems == 0 then throwError "No theorems found"
  for n in [`Recon.classification, `Recon.singleton, `Recon.reflected_restore,
      `Recon.Universal.classification, `Recon.Universal.four, `Recon.A.criterion,
      `Recon.A.arithmetic, `Recon.A.bit, `Recon.A.obstruction_four, `Recon.all_A,
      `Recon.A.realization, `Recon.A.degree, `Recon.A.catalog, `Recon.A.signed,
      `Recon.entropy_pair, `Recon.two_integers] do
    let some ci := env.find? n | throwError "Listed theorem {n} is missing"
    unless ci matches .thmInfo _ do throwError "Listed name {n} is not a theorem"
    let some idx := env.getModuleIdxFor? n | throwError "Listed theorem {n} has no defining module"
    let m := env.header.moduleNames[idx.toNat]!
    unless onDisk.contains m do throwError "Listed theorem {n} is defined in {m}, outside {src}"
  for r in roots do
    for a in <- liftCoreM (collectAxioms r) do
      unless ok.contains a do throwError "{r} depends on unexpected axiom {a}"
  logInfo m!"Recon audit: {modules} modules, {roots.size} declarations, {theorems} theorems, 16 listed theorems present, all axioms within propext/Classical.choice/Quot.sound"

#print axioms Recon.classification
#print axioms Recon.singleton
#print axioms Recon.reflected_restore
#print axioms Recon.Universal.classification
#print axioms Recon.Universal.four
#print axioms Recon.A.criterion
#print axioms Recon.A.arithmetic
#print axioms Recon.A.bit
#print axioms Recon.A.obstruction_four
#print axioms Recon.all_A
#print axioms Recon.entropy_pair
#print axioms Recon.two_integers
