SOURCE 78223b5e02b5c849bc16d06d2ac40a7e8ba417eb573e8a927c0a5cc30ab2c973
# A sharp switching threshold for smooth 4-ring calibration models

The excerpts give the known-K optimum `a = arccos(2/3)` (about 48.19 degrees) in `Connections/Track1B/RingKick.lean`, `optimal_kick`, and the gain-and-clock optimum `b = arccos((3 sqrt(33) - 12)/17)` (about 72.07 degrees) in `D/Optimal`, `optimal` and `best_threshold`. Even with these exact kicks and zero cross-slopes, smooth normalized losses can produce a direct switch or an intermediate optimum.

**Lean theorem target.** On any type, let `f` and `g` be nonnegative real-valued losses with distinct unique zeros `a` and `b`, respectively, and `f(b) = g(a) = 1`. Define `L_w(x) = (1-w)f(x) + w g(x)`. At least one of `a` and `b` minimizes `L_w` for every `w` in `[0,1]` if and only if `f(x) + g(x) >= 1` for every `x`. Under this condition, `a` uniquely minimizes for `0 <= w < 1/2`, `b` uniquely minimizes for `1/2 < w <= 1`, and the minimizers at `w = 1/2` are exactly the points where `f + g = 1`.

**Proof.** At `w = 1/2`, both named kicks have loss `1/2`, so either minimizes exactly when the sum inequality holds. Given that inequality, the excess loss of any point other than `a` over `a` is positive at `w = 0` and nonnegative at `w = 1/2`. Affinity makes it positive throughout `0 <= w < 1/2`. Comparing with `b` at `w = 1/2` and `w = 1` gives the second strict range. If the losses are differentiable and both kicks are interior, the sum has a minimum at each kick. Its derivative vanishes there, as do `f'(a)` and `g'(b)` by individual optimality. Thus `g'(a) = f'(b) = 0` is necessary.

**New model assumption.** Use the affine angle coordinate `x = (angle-a)/(b-a)` on `[-1/8,9/8]`. For `0 <= t <= 2`, set `f(x) = x^2 ((2-x)^2 - t(1-x)^2)` and `g(x) = f(1-x)`. The bracket is at least `2-x^2 > 0` on this interval, so the unique zeros are `0` and `1`. The cross-values are one and the cross-slopes vanish, since `f'(1) = 0`. Expansion gives `f(x) + g(x) - 1 = 2(1-t)x^2(1-x)^2`. Therefore a direct switch with exactly the two kicks tied at equal weight occurs for `t < 1`. At `t = 1`, every angle ties at equal weight. For `t > 1`, the angle midpoint beats both kicks at equal weight.

**Discriminating negative test.** At `t = 2` and `w = 1/2`, the midpoint has loss `7/16` and each named kick has loss `1/2`, despite both cross-slopes vanishing.

The Lean target is abstract. Classifying the actual Kuramoto mixture still requires a common admissible interval and the specified rate-to-loss maps for both objectives.
