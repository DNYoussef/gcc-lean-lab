SOURCE 60bc10e06c4380d975d265af0e3f5e822122a16cf4088aca68543aeccd61e3f8
Sharp dependence on horizon and neutral-node gap

**Lean theorem target.** Take the reference mixture with weights 125/16 at one and 2025/16 at one third. Let H be an integer at least four, let the gap gamma lie between zero and two thirds, and let epsilon lie between zero and one. Consider finite positive mixtures with nodes in [0, 1 - gamma] or at one whose first four moments, starting at order zero, differ from the reference by at most epsilon each. Set L to the smaller of H and the reciprocal gap, using H at zero gap. The supremum of absolute errors over these mixtures and orders four through H lies between one sixth and 136 times the smaller of one and epsilon times L.

**Proof.** Write a = 1/3 and p(x) = (1-x)(x-a)^2. This nonnegative cubic vanishes on the reference nodes. Its absolute coefficient sum is at most four, so its weighted sum over any admissible mixture is at most four epsilon.

Twice applying the difference-of-powers identity gives
`x^k = a^k + k a^(k-1)(x-a) + (x-a)^2 Q(x)`,
where the coefficient of `x^i` in Q is `(k-1-i)a^(k-2-i)` for i from zero through k-2. These coefficients sum to at most `1/(1-a)^2 = 9/4` by the geometric series. Replace Q by Q(1) to obtain a quadratic with absolute coefficient sum at most seven, since `k a^(k-1) <= 1`. Its moment error is at most seven epsilon. On the permitted nodes below one, `1-x^i <= min(i(1-x),1)`, so the replacement error is bounded by `(9/4)L p(x)`. At one it vanishes. The replacement is exact on the reference nodes, giving total error at most 16 epsilon times L. Both moments also lie between zero and 136 by the order-zero bound.

For the lower bound, set d to the larger of gamma and 1/H. Move mass `min(1,epsilon/(3d))` from one to 1-d. Each observed error is at most epsilon. Since `Hd >= 1`, Bernoulli's inequality gives `(1-d)^H <= 1/2`. The order-H error therefore reaches the claimed lower bound.

**Negative test.** With gamma equal to 1/H and epsilon equal to 3/H, the error stays at least one half as the observation tolerance tends to zero. A Lipschitz constant independent of both horizon and gap fails.

E/Moments and U/MomentPrediction supply the reference. The estimate quantifies the transition between U/MomentStability's finite-horizon setting and the excerpt's neutral-node drift.
