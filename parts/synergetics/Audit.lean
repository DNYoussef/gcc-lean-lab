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
  let table ← IO.FS.readFile "parts/synergetics/ledger/Theorems.tsv"
  let entries := ((table.splitOn "\n").drop 1).filter (· != "")
  let mut missed : Array String := #[]
  for row in entries do
    let n := ((row.splitOn "\t").headD "")
    if !(env.find? n.toName matches some (.thmInfo _)) then
      missed := missed.push n
  unless missed.isEmpty do throwError "Missing public theorems {missed}"
  logInfo m!"Checked all {entries.length} names in ledger/Theorems.tsv."
