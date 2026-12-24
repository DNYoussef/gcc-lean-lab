import Capstone

namespace ExtraFormulaBinding
noncomputable section

example : Capstone.result 12 = LogStateTime.power (-2) := by rfl
example : Capstone.result 21 = Accumulation.run (TimeGrid.coeff (-2/1) 2) 2 := by rfl
example : Capstone.result 22 = Accumulation.run (TimeGrid.coeff (-2/1) 4) 4 := by rfl
example : Capstone.result 52 = LogStateTime.power (-1) := by rfl
example : Capstone.result 61 = Accumulation.run (TimeGrid.coeff (-1/1) 2) 2 := by rfl
example : Capstone.result 62 = Accumulation.run (TimeGrid.coeff (-1/1) 4) 4 := by rfl
example : Capstone.result 92 = LogStateTime.power (-1/2) := by rfl
example : Capstone.result 101 = Accumulation.run (TimeGrid.coeff (-1/2) 2) 2 := by rfl
example : Capstone.result 102 = Accumulation.run (TimeGrid.coeff (-1/2) 4) 4 := by rfl
example : Capstone.result 120 = LogTimeState.endpoint (-2) := by rfl
example : Capstone.result 124 = LogTimeState.endpoint (-1) := by rfl
example : Capstone.result 128 = LogTimeState.endpoint (-1/2) := by rfl
example : Capstone.result 132 = LogStateTime.decode (Real.log (3/2)) (Real.sqrt (3/2)) := by rfl
example : Capstone.result 136 = LogTimeState.endpoint (1/2) := by rfl
example : Capstone.result 141 = RepeatedLogTime.run 2 2 := by rfl
example : Capstone.result 142 = RepeatedLogTime.run 4 4 := by rfl
example : Capstone.result 143 = RepeatedLogTime.run 8 8 := by rfl
example : Capstone.result 144 = LogTimeState.endpoint (3/2) := by rfl
example : Capstone.result 148 = LogTimeState.endpoint (2) := by rfl
example : Capstone.result 152 = LogTimeState.endpoint (3) := by rfl
example : Capstone.result 156 = LogTimeState.endpoint (4) := by rfl
example : Capstone.result 172 = LogStateTime.power (1/2) := by rfl
example : Capstone.result 181 = Accumulation.run (TimeGrid.coeff (1/2) 2) 2 := by rfl
example : Capstone.result 182 = Accumulation.run (TimeGrid.coeff (1/2) 4) 4 := by rfl
example : Capstone.result 213 = Real.exp (RepeatedLogState.run 2 2) := by rfl
example : Capstone.result 214 = Real.exp (RepeatedLogState.run 4 4) := by rfl
example : Capstone.result 215 = Real.exp (RepeatedLogState.run 8 8) := by rfl
example : Capstone.result 252 = LogStateTime.power (3/2) := by rfl
example : Capstone.result 261 = Accumulation.run (TimeGrid.coeff (3/2) 2) 2 := by rfl
example : Capstone.result 262 = Accumulation.run (TimeGrid.coeff (3/2) 4) 4 := by rfl
example : Capstone.result 292 = LogStateTime.power (2) := by rfl
example : Capstone.result 301 = Accumulation.run (TimeGrid.coeff (2/1) 2) 2 := by rfl
example : Capstone.result 302 = Accumulation.run (TimeGrid.coeff (2/1) 4) 4 := by rfl
example : Capstone.result 332 = LogStateTime.power (3) := by rfl
example : Capstone.result 341 = Accumulation.run (TimeGrid.coeff (3/1) 2) 2 := by rfl
example : Capstone.result 342 = Accumulation.run (TimeGrid.coeff (3/1) 4) 4 := by rfl
example : Capstone.result 372 = LogStateTime.power (4) := by rfl
example : Capstone.result 381 = Accumulation.run (TimeGrid.coeff (4/1) 2) 2 := by rfl
example : Capstone.result 382 = Accumulation.run (TimeGrid.coeff (4/1) 4) 4 := by rfl

end
end ExtraFormulaBinding
