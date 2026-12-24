# A positive margin for M4 subrectangles

On M4 take times from 1 to 3/2 and states from 1/2 to an upper state at most 13/10. The slope is twice time minus state squared. Its smallest value on the largest such box is 31/100, so the logarithm of its magnitude is smooth throughout. Every ordered subrectangle has a mixed log-slope increment at least **32/121 times its area**. The increment is the sum at the lower-left and upper-right corners minus the sum at the other two. The bound also covers a subrectangle of zero area.

For the general slope k x - y^2, assume k and the minimum state l are positive and the slope is strictly positive even at the earliest time and largest state. Write b for the latest time. The mixed derivative of log slope is 2 k y divided by slope squared. The numerator is at least 2 k l. The slope never exceeds k b - l^2. This gives the margin 2 k l / (k b - l^2)^2, which integrates over any subrectangle. On a nondegenerate box this is the best uniform area coefficient: averages over shrinking rectangles at (b,l) tend to the mixed derivative there. The sharpness observation follows by continuity.

The [Lean proof](PositiveSlack.lean) obtains the finite lower bound directly from the four positive values. Write P for the diagonal product, Q for the other product, and let the states in the subrectangle be w and z. Then P-Q is k times the area times (w+z), at least 2 k l times the area. P is at most the square of k b - l^2. Finally log(P/Q) is at least (P-Q)/P, by applying log(t) <= t-1 to t = Q/P. At k = 2, b = 3/2 and l = 1/2 the numerator is 2 and the largest slope is 11/4, giving 32/121. This is a statement about the specified box. Showing that a trajectory stays inside it is a separate task.

Positive states alone do not justify this coefficient on a negative-slope box. For k = 1, times [1,2] and states [2,3], the same substitution would give one times unit area. The actual increment is log(21/16), strictly less than one. A different maximum of the absolute slope would be needed there. The positive margin bounds log-slope increments. It places no lower bound on numerical endpoint error.

## Replay and interface

Keep the sibling [Balanced source](../Balanced/Balanced.lean) in place.
Use the package index described in the [Balanced guide](../Balanced/README.md).
From this folder run the following with Python 3.10 or newer and Git.
Replace both paths with your local files.

```
python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"
```

[The verifier](verify.py) checks the local Lean 4.28.0 and mathlib revisions, checks the hash of the imported module, rebuilds both modules, inspects the axiom reports, then requires the reversed negative-field claim to fail. It uses one compiler job and one thread at a time.

The public declarations are `PositiveSlack.field_bounds`, `PositiveSlack.margin_pos`, `PositiveSlack.density`, `PositiveSlack.m4_density` and `PositiveSlack.negative_field_counterexample`. The density statement uses the interval-order arguments and mixed increment from `BalancedRectangle`. The margin inequality and M4 specialization are formal statements. Optimality of the area coefficient is the additional calculus argument above.

Look for `REJECTED_NEGATIVE_FIELD_MARGIN` and `POSITIVE_SLACK_OK`.
