import Connections.FisherOrientation.RestrictedFisher

/-!
# Fisher and orientation lane (wave 2)

* `RestrictedFisher` (I19, Park brief): `G = W^T (diag p - p p^T) W` equals the covariance of
  the finite-step log-softmax readout; `G = a C_S + b C_R + ab dd^T`; `G - a C_S` is positive
  semidefinite.
-/
