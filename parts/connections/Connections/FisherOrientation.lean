import Connections.FisherOrientation.RestrictedFisher
import Connections.FisherOrientation.OrientationBound

/-!
# Fisher and orientation lane (wave 2)

* `RestrictedFisher` (I19, Park brief): `G = W^T (diag p - p p^T) W` equals the covariance of
  the finite-step log-softmax readout; `G = a C_S + b C_R + ab dd^T`; `G - a C_S` is positive
  semidefinite.
* `OrientationBound` (I20, Cohn brief): copies sharing a common `q`-dimensional subspace, each
  of dimension at most `r`, need `m >= ceil((N - q)/(r - q))` copies to span an
  `N`-dimensional space; the E8 numbers give `m >= 4` under these hypotheses. The E8 attainment (rank 330) is not
  proved.
-/
