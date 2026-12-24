# The oscillating M4 clock preserves optimal flatness

The amplitude can vary continuously between -1 and 1. Every such clock has the same best uniform log-slope error on the chosen M4 rectangle. The proof controls the entire rectangle, including points arbitrarily close to its edges. Endpoint accuracy of a numerical solver is a separate measurement.

## Why the perturbation fits

Let W be the total unperturbed clock span, J its positive derivative, and r the fraction of that span elapsed. Assume J reaches an upper bound at the right endpoint b. The mean-value theorem applied on each side of x gives

    W min(r,1-r) <= J(b) min(x-a,b-x).

Write K = m (h-l), where m bounds the mixed log-slope increment per unit area. The amplitude scale is D = K W / (4 J(b)). If K (b-a) <= 4, then 0 <= D <= 1. The clock derivative multiplies J by 1+u, with u = c D r (1-r) cos(w r). The multiplier stays at least 3/4. The inequalities |log(1+u)| <= 2 |u| and r (1-r) <= min(r,1-r) give

    |log(1+u)| <= (K/2) min(x-a,b-x).

This is exactly the hypothesis of NonuniqueOptimum.perturbOptimal. Adding log(1+u) to the fitted time term subtracts it from the transformed log-slope. The least feasible uniform error is one quarter of the full corner increment. At normalized clock phase one half, the derivative multiplier is 1 + (c D/4) cos(w/2). At either endpoint it equals one.

## Which M4 statements are checked

[CertifiedClock.lean](CertifiedClock.lean) proves the result for time 1 through 3/2, lower state 1/2 and upper state h from 1/2 through 13/10. The bound m = 32/121 comes from the imported mixed-increment theorem. The M4 theorem requires only that the proposed baseline clock T has derivative J(x) = sqrt((2x-1/4)(2x-h^2)) on the interval. It proves the other regularity and budget conditions. The bound works at every real frequency. For nonzero frequency, changed_derivative also checks the trigonometric clock primitive used in the numerical comparison and proves its derivative equals the stated J multiplier.

The remaining link to the literal inverse-hyperbolic-cosine baseline formula follows by ordinary differentiation for h > 1/2. Put s = 2x-(1/4+h^2)/2 and d = (h^2-1/4)/2. Then s>d>0 and J=sqrt(s^2-d^2). The derivatives of s, J and acosh(s/d) are 2, 2s/J and 2/J respectively. Differentiating T=(sJ-d^2 acosh(s/d))/4 therefore gives J. The Lean specialization accepts this derivative as a hypothesis. At h=1/2 the literal program divides by zero in s/d, while the theorem still applies to any primitive of J. Finite-precision inverse iterations, solver stage containment, endpoint errors and their signs are outside this proof.

## Replay

From this folder run [verify.py](verify.py) with Python 3.10 or newer and
Git. Replace both paths with local files. Use the package index described
in the [Balanced guide](../Balanced/README.md).

```
python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"
```

The checker uses Lean 4.28.0 and Mathlib at
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. It checks the source hashes
of the three dependencies before building [Balanced](../Balanced/Balanced.lean),
[Nonunique](../Nonunique/Nonunique.lean),
[PositiveSlack](../PositiveSlack/PositiveSlack.lean) and CertifiedClock in
a clean temporary directory. It checks the nine named axiom reports in
CertifiedClock. An oversized amplitude must fail because it makes the
midpoint multiplier negative. Look for `REJECTED_UNRESTRICTED_AMPLITUDE`
and `CERTIFIED_CLOCK_OK`.

For the dependencies' own axiom checks and separate negative controls, use
the Balanced guide above and the [nonuniqueness](../Nonunique/README.md)
and [positive margin](../PositiveSlack/README.md) guides.
