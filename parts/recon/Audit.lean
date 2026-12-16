import Recon
import Lean.Util.CollectAxioms

/-! Axiom audit for the Reconstruction library (Recon and Bridge modules). Run with
`lake env lean parts/recon/Audit.lean`. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mine (m : Name) : Bool := (`Recon).isPrefixOf m || (`Bridge).isPrefixOf m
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
