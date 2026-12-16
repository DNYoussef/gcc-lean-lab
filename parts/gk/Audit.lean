import GKResearchLab
import Lean.Util.CollectAxioms

/-! Fail the build if any safe kernel declaration in a toolkit module depends on an
unapproved axiom, including the placeholder axiom. Checks private helpers,
instances and safe generated constants as well as the public interface. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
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
  for line in (index.splitOn "\n").drop 1 do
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
  if modules != 55 || roots.isEmpty then throwError "The full set of modules was not imported"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected axiom dependency {a}"
  logInfo m!"Audited {roots.size} safe kernel declarations from {modules} project modules."
  logInfo m!"Checked {thms} named theorems and {other} other public entries against the source index."
  logInfo m!"Transitive axiom dependencies {state.axioms}"
