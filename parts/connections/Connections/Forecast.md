# A bad neighbor is a forecast. When can we skip a setting?

Suppose we know every setting's work and formula size. We have measured
validity and raw error for only some settings. Keep all measured settings.
Can we discard a whole region of unmeasured ones while preserving exactly
the passing Pareto frontier, including every tied identity?

Assume the error floor is no larger than the tolerance.
[The criterion](Forecast.lean#L45) gives an exact answer when unseen
validity and errors may vary freely. For each setting to be removed,
find a measured setting that

1. is valid and reaches the error floor,
2. scores at least as well on both work and size, and
3. scores strictly better on work or size.

Different removed keys can use different witnesses. One witness can
cover a whole region. A neighboring miss can suggest where to look for
a certificate. Its failure alone cannot supply one.

## Why both directions hold

**Enough.** That assumption makes a valid measurement at or below the
floor pass tolerance. No unseen
key can score better on error. Each removed passing key therefore loses
to its witness. If it could beat a survivor, that same witness would
beat the survivor too. Deleting the whole batch neither removes an
undominated identity nor creates one.

**Necessary under free completion.** Fix any proposed deletion without
such a witness. Preserve all observations. Let this one hidden key be
valid with zero error and make every other hidden key invalid. Only
a measured key at the floor with a strict resource improvement could
beat it. There is none. The deleted key belongs to the full frontier
in this possible completion, even if another key ties it exactly.
The argument works for arbitrarily many measured neighbors.

The quantifiers matter. Each completion must have the same frontier
before and after deletion. Different completions may have different
frontiers. This is a worst-case information statement. A proven relation
between neighboring errors, shared validity or a sharper analytic bound
can rule out the counterexample and justify further cuts.

## Small check

[The two-key example](Forecast.lean#L115) uses error floor 1 and tolerance
10. Both sizes are 3. The measured valid key costs 4. If it has error 1,
skipping an unseen key costing 5 is safe. Dropping its cost to 4 permits
an exact tie and makes deletion unsafe. [With measured error 2](Forecast.lean#L120),
the key passes tolerance but misses the floor. The unseen cost-5 key
could score 1 and belong to the frontier. If the measurement has error 11,
even the cost-5 key could be the only passing choice.

## Reading the scores

Eligibility uses validity and raw error at or below tolerance. Ranking
uses the larger of raw error and the floor. Lower scores win. Natural
numbers can encode ordered levels on a finite menu. Preserve equality
and order, including zero, floor and tolerance. For example, a floor
of one part in ten trillion is below a tolerance of one part in a
million. Exact increasing logarithms on positive scored values preserve
the comparisons. For rounded work scores require strict improvement in
the compared scores, even if raw costs differ. If rounding merges
above-floor error scores with the floor, the necessity statement needs
the actual best score class. Keeping the raw floor test is conservative
provided scoring remains monotone.

No implementation, numeric accuracy, speedup or adaptive search behavior
is certified. The guarantee concerns the passing frontier in a fixed menu.

Run lean -j1 -DwarningAsError=true Forecast.lean with Lean 4.28.0 and Std.
For a negative control change the first work increment in casesChecked
from 1 to 0. The decision proof rejects the resulting tie deletion.
