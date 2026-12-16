import Discovery
import Lean.Util.CollectAxioms

/-! Fail if any theorem in the Discovery namespace depends on an axiom other
than propext, Classical.choice and Quot.sound, if the selection is empty, or
if fewer than 285 theorems are found. 285 is the count on Lean 4.28. It
includes compiler-generated lemmas (equation, congruence and structure
lemmas), whose number depends on the Lean version: the two Lean 4.19
builds counted 139 + 143 = 282.
Run with `lake env lean parts/discovery/Audit.lean`. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env <- getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, ci) in env.constants.toList do
    if (`Discovery).isPrefixOf c && !c.isInternal then
      if let .thmInfo _ := ci then
        n := n + 1
        for a in <- liftCoreM (collectAxioms c) do
          unless ok.contains a do
            throwError "{c} depends on unexpected axiom {a}"
  if n == 0 then throwError "No Discovery theorems selected"
  if n < 285 then throwError "Only {n} Discovery theorems found, expected at least 285"
  logInfo m!"Discovery theorems audited: {n}; all use only propext, Classical.choice, Quot.sound"
