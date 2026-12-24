SOURCE 345bf697c97927127e27ac50a7f51299dd9f03c5eb447b58ac8cad2dfd56241e
Sharp partition-visible resistance with fixed-mass improvement

Lean target in plain English. For a finite connected conductance network partitioned into at least two nonempty blocks, every full-support reference probability and positive density satisfy eight times visible entropy at most cross-block resistance diameter times production. The largest universal entropy multiplier is eight divided by that diameter.

Use homogeneous entropy `Ent(f) = mean(f log f) - mean(f) log(mean(f))`. Visible entropy applies this to conditional means with block weights. Production sums `c(a-b)(log a-log b)` over unordered edges with endpoint densities `a,b`. Write `E` for conductance energy, summing squared differences.

The entropy Hessian is positive semidefinite by Cauchy-Schwarz. Thus Jensen bounds visible entropy by expected entropy after sampling one conditional representative per block. On each sampled box of density values, convexity bounds entropy by its maximum at a corner. A corner uses just two values, `s^2,t^2`, with `s <= t` and upper-end weight `p` given by a subset of block masses. Constant corners have zero entropy.

With `s,p` fixed, binary entropy `F(t)` has `F(s)=F'(s)=0`. Direct differentiation gives `F''(t)=2p log(u/p)+4p(1-u)`, where `u=p t^2/((1-p)s^2+p t^2)`. Maximizing over `p <= u <= 1` gives `C(p)=2p(1-log(2p))` for `p <= 1/2`, and `4p(1-p)` otherwise. Hence entropy is at most `C(p)(t-s)^2/2`. Every representative pair satisfies `(t-s)^2 <= Rcross E(sqrt(f))`, and edgewise integral Cauchy-Schwarz gives `4 E(sqrt(f)) <= production`. This proves the target since `C(p) <= 1`. It also improves the coefficient on the production side to the maximum `C(p)` over nontrivial block subsets, strictly below one when none has half the mass.

For sharpness, choose a maximizing cross-block pair and a resistance-extremizing potential `h`. For `f=(1+epsilon h)^2`, production divided by `epsilon^2` tends to `4 E(h)` and visible entropy divided by `epsilon^2` tends to twice the variance of the conditional means of `h`. Then let full-support reference laws approach equal mass on the pair. The variance tends to one quarter of the squared pair difference, giving equality in the limiting ratio.

Negative test. On Astra's three-vertex path, block masses one quarter and three quarters give coefficient at most `(1+log 2)/2`, ruling out sharpness at those fixed masses.

This proves Astra I's sampling route using D/Uniform's universal normalization and D/SharpRate's variable-reference sharpness regime. The fixed-mass improvement concerns visible entropy, whereas EN/ConditionalRate concerns within-fiber entropy.