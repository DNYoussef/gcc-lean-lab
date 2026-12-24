# When should the next observation be bought?

A person can stop and choose an action, or pay to see a reading before
acting. The reading may leave several states possible. An observation is
useful if its effect on the eventual decision can justify its cost.

[Rule.lean](Rule.lean) separates the possible states from the quantities
assigned to them. [Cells.lean](Cells.lean) and [FiniteRule.lean](FiniteRule.lean)
study how to enumerate those possibilities. For the finite model,
`finite_optimal` proves a least bound under the specified observation
menu, nonnegative prices and finite step budget.

[Threshold.lean](Threshold.lean) and [Calibration.lean](Calibration.lean)
show how to price a failed decision and when the least worst-case cost
certifies that a safe plan exists. Both keep the same observation model.

[Rule.lean](Rule.lean) imports [the observer library's Decision](../../research/observer/Decision.lean).
The [companion check](../README.md#reproduce-the-proof-checks) builds
the separate cost example under the name StudyDecision. Import the
local Calibration proof as StudyCalibration.
