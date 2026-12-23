import Connections.EntropyPath.FixedLaw
import Connections.EntropyPath.Path3

/-!
# Entropy decay at a fixed equilibrium law (plan item 2.8, idea I47)

* `FixedLaw` defines alpha(p) as the infimum of D/H over normalized densities
  with positive entropy. It is the best rate when this set of quotients is
  nonempty and bounded below. For a nonempty set, a bound 8 H <= C D on
  every normalized density with C > 0 gives 8/C <= alpha(p).
  For nonnegative conductances, a probability law p and a test h with
  Var_p(h) > 0, `lawRate_le` gives alpha(p) <= 2 E(h)/Var_p(h).
* `Path3` takes strictly positive conductances w1 and w2 and a full-support
  probability law p on three vertices. Write R = 1/w1 + 1/w2 for the series
  resistance. Then 8/R < alpha(p) by `path_strict`. The lower bound in
  `path_bounds` is 8/((1 - g) R), where g = p_1 (w1 w2)^2 / (8 (w1 + w2)^4).
  These estimates leave the exact value open.
-/
