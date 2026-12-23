import Connections.SingularControl.Regimes
import Connections.SingularControl.Frame
import Connections.SingularControl.Leading

/-! Singular control regimes for the minimum-norm cost.

`Regimes` gives the abstract scaled limits and an exact-lift criterion.
`Frame` applies them to the rate map assuming `LeadingLaw` for the chosen norm.
`Leading` proves that law for the Euclidean norm and `k >= 1`. In this
case the first limit applies to all commands. The second still requires
`S = 0` and the third requires `S = F = 0`. -/
