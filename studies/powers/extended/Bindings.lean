import AllCounts

set_option autoImplicit false

namespace Bindings
noncomputable section

-- Ten fixed readings per axis, explicit midpoint.
-- Decision.optima and Decision.opposite32 cover 1, 2, 4 and 8 steps.
-- AllCounts.optima covers all positive counts with the same readings.
-- Check all 14 new grid labels directly against their recurrences.
theorem row205 : AllCounts.extra 205 = Accumulation.run (TimeGrid.coeff (-2/1) 3) 3 := by rfl
theorem row215 : AllCounts.extra 215 = Accumulation.run (TimeGrid.coeff (-1/1) 3) 3 := by rfl
theorem row225 : AllCounts.extra 225 = Accumulation.run (TimeGrid.coeff (-1/2) 3) 3 := by rfl
theorem row245 : AllCounts.extra 245 = Accumulation.run (TimeGrid.coeff (1/2) 3) 3 := by rfl
theorem row265 : AllCounts.extra 265 = Accumulation.run (TimeGrid.coeff (3/2) 3) 3 := by rfl
theorem row275 : AllCounts.extra 275 = Accumulation.run (TimeGrid.coeff (2/1) 3) 3 := by rfl
theorem row285 : AllCounts.extra 285 = Accumulation.run (TimeGrid.coeff (3/1) 3) 3 := by rfl
theorem row295 : AllCounts.extra 295 = Accumulation.run (TimeGrid.coeff (4/1) 3) 3 := by rfl
theorem row235 : AllCounts.extra 235 = RepeatedLogTime.run 3 3 := by rfl
theorem row253 : AllCounts.extra 253 = Real.exp (RepeatedLogState.run 3 3) := by rfl
theorem row255 : AllCounts.extra 255 = Ordinary.run 3 3 := by rfl
theorem row435 : AllCounts.extra 435 = RepeatedLogTime.run 5 5 := by rfl
theorem row453 : AllCounts.extra 453 = Real.exp (RepeatedLogState.run 5 5) := by rfl
theorem row455 : AllCounts.extra 455 = Ordinary.run 5 5 := by rfl

theorem partition :
    EveryCount.obligations.length = 72 /\ Reuse.known.length = 58 /\
    EveryCount.fresh.length = 14 /\
    EveryCount.obligations.Nodup /\
    (Reuse.known ++ EveryCount.fresh).Nodup /\
    EveryCount.obligations.all
      (fun i => (Reuse.known ++ EveryCount.fresh).contains i) = true := by
  decide +kernel

end
end Bindings

#print axioms Bindings.row205
#print axioms Bindings.row215
#print axioms Bindings.row225
#print axioms Bindings.row245
#print axioms Bindings.row265
#print axioms Bindings.row275
#print axioms Bindings.row285
#print axioms Bindings.row295
#print axioms Bindings.row235
#print axioms Bindings.row253
#print axioms Bindings.row255
#print axioms Bindings.row435
#print axioms Bindings.row453
#print axioms Bindings.row455
#print axioms Bindings.partition
