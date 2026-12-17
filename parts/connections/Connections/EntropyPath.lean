import Connections.EntropyPath.FixedLaw
import Connections.EntropyPath.Path3

/-!
# Entropy decay at a fixed equilibrium law (plan item 2.8, idea I47)

* `FixedLaw`: the fixed-law best rate alpha(p) = inf D/H and generic two-sided bounds
  8/C <= alpha(p) (from any pointwise bound 8 H <= C D, with C > 0 and the quotient set
  nonempty; alpha(p) is the best rate only in that case) and alpha(p) <= 2 E(h)/Var_p(h).
* `Path3`: on the 3-vertex path with conductances w1, w2 and any full-support law p,
  8/R < alpha(p) (`path_strict`), with the explicit gain
  alpha(p) >= 8/((1 - g) R), g = p_1 (w1 w2)^2 / (8 (w1 + w2)^4) (`path_bounds`).
  No closed form for alpha(p) is proved.
-/
