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
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut roots : Array Name := #[]
  let mut modules := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`Kur).isPrefixOf modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Axiom {ci.name} declared in {modName}"
        if ci.isUnsafe then throwError "Unsafe declaration {ci.name} in {modName}"
        roots := roots.push ci.name
  if modules != 24 then throwError "Expected 24 Kur modules, found {modules}"
  for r in roots do
    for a in <- liftCoreM (collectAxioms r) do
      unless ok.contains a do throwError "{r} depends on unexpected axiom {a}"
  logInfo m!"Kuramoto audit: {modules} modules, {roots.size} declarations, all axioms within propext/Classical.choice/Quot.sound"
