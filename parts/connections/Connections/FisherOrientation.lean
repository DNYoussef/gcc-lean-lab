import Connections.FisherOrientation.RestrictedFisher
import Connections.FisherOrientation.OrientationBound

/-!
# Fisher and orientation lane (wave 2)

* `RestrictedFisher` takes p = softmax(c). For a token i drawn from p,
  column k of the readout is the change in log probability of i when
  logits c shift by t_k times column k of W, divided by t_k. Each t_k
  must be nonzero. Here `logSoftmax` uses the expanded formula, the
  logit minus the log of the normalizer. The covariance over i is
  G = W^T (diag p - p p^T) W. For a nonempty subset S and a nonempty
  complement R with masses a and b, conditional covariances C_S and C_R,
  and difference d of conditional means, G = a C_S + b C_R + ab dd^T.
  Thus G - a C_S is positive semidefinite.
* `OrientationBound` considers m subspaces of dimension at most r, all
  containing a common q-dimensional subspace. If they span a space of
  dimension N, then N <= q + m (r - q). For r > q this gives
  m >= ceil((N - q)/(r - q)). The E8 dimensions N = 330, r = 120 and
  q = 36 require at least four copies under these assumptions.
  This leaves attainment by four copies open.
-/
