import Connections.SingularControl.Regimes
import Connections.SingularControl.Frame
import Connections.SingularControl.Leading

/-! Wave 2, item W3 (I03): singular control regimes for the minimum-norm cost.
`Regimes` holds the abstract scaled-limit lemmas and the exact-lift
criterion; `Frame` instantiates them on the repository's rate map and source
placement, with the source's 3888 leading law as a hypothesis, for any norm;
`Leading` proves that law for the Euclidean norm and every `k >= 1`, so the
three scaled limits hold there with no hypothesis left. -/
