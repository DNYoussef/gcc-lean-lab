import CrossMath
import Observations
import Lean.Util.CollectAxioms

/-! Fail the build if any safe kernel declaration in a project module depends on an
unapproved axiom, including the placeholder axiom. Checks private helpers,
instances and safe generated constants as well as the public interface. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`Observations).isPrefixOf modName || (`GKRelatives).isPrefixOf modName ||
        (`GKLogMetric).isPrefixOf modName || (`GKResearchBridges).isPrefixOf modName ||
        (`CrossMath).isPrefixOf modName || (`GrossmanKatz).isPrefixOf modName ||
        (`Synergetics).isPrefixOf modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isUnsafe && !ci.name.isInternal then throwError "Unsafe declaration {ci.name}"
        if ci.isUnsafe then continue
        roots := roots.push ci.name
        if ci.isAxiom then throwError "Project axiom {ci.name}"
  if roots.isEmpty then throwError "No project declarations were imported"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Audited {roots.size} safe kernel declarations from {modules} project modules."
  logInfo m!"Transitive axiom dependencies {state.axioms}"
