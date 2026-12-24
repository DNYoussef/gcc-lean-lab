# How close can a shortcut come and still be safe?

Suppose a guide recommends a setting close to the lowest score.
Can you trust the score alone? The answer depends on how far the first
dominated setting lies from the minimum.

Start with a fixed nonempty menu of valid settings passing the raw
error limit. Compare floored error, work and size, all lower is better.
A setting is dominated if another matches or improves all three and
improves at least one. Tied settings are separate identities.

**Practical rule.** If you already have the full frontier, choose on it.
If you have the whole passing table, compare the recommendation directly
against it. Otherwise a certified margin can suffice. A short list alone
does not establish a margin for an unsearched menu.

## Two different guarantees

Freeze a real score per setting, including any normalization constants.
Let d be a nonnegative bound on the absolute error in each displayed score and e be the
nonnegative slack allowed in selection. Include ties at the cutoff.

- **Exact benchmark.** Compare the displayed candidate with a known,
  exact minimum. A candidate can qualify precisely when its true excess
  over that minimum is at most e plus d ([fixed](ApproximateChoice.lean#L49)).
- **Recomputed benchmark.** Compare with the lowest displayed score.
  A candidate can qualify precisely when its true excess is at most
  e plus twice d ([band](ApproximateChoice.lean#L25)). One displayed
  score can move down by d while all its rivals move up by d.

For the second rule, [margin](ApproximateChoice.lean#L61) proves that
every possible return lies on the frontier exactly when every dominated
setting lies strictly beyond that enlarged allowance. If all passing
settings are efficient, there is nothing to check. No monotonicity of
the scalar score is assumed. Even an exact minimizer of a worst loss
can be dominated when that loss ties across different triples.

The converses allow any independent changes within the stated bounds.
A fixed rounding convention can couple the errors. The margin remains
sufficient then, but failing the margin test need not predict a failure
of that particular convention. These tests concern the final scalar,
not rounding of eligibility, changes in the loss triples or new scales
fitted to a shorter menu.

## Where the cutoff lands in two rows

Take a two-setting menu with the scores below. It models a comparison of
two midpoint settings for fourth-power cooling. The relative error cap
is one part per million. The ranking floor is one part in ten trillion.
Treat the two triples as the complete input to this example. The keys
are labels. No external table or prediction run is required.

| Key | Given relative error | Work | Size | Worst loss on frozen scales |
| --- | ---: | ---: | ---: | ---: |
| 682 | 7.740323680041853e-9 | 30724 | 77 | 20/32 |
| 66 | 1.134761409104986e-8 | 30724 | 78 | 21/32 |

Key 682 uses the same work while improving both size and error.
The theorem [cooling](ApproximateChoice.lean#L74) checks the comparison
of the printed decimals and the size gap. The [boundary](ApproximateChoice.lean#L82)
example checks that independent changes of at most 1/64 suffice to
tie these two scores. They can both display 41/64.

## How to check the example

The usual selection rule excludes dominated choices before scoring.
Here we deliberately score both settings. For each of the following
three fixed scales, the lower endpoint has cost zero and the upper
endpoint has cost one. These endpoints are given independently of the
two rows. Take the maximum of the three costs.

- For relative error use a logarithmic scale from 5.444054006637622e-12
  to 7.423493294522808e-7.
- For work use a logarithmic scale from 1030 to 294917.
- For size use a linear scale from 57 to 89.

The two maximum costs come from size. Verify the logarithmic terms
without rounding by using exact rational powers. For a positive value
v on a scale from a to b, the logarithmic cost is less than n/32
exactly when (v/a)^32 is less than (b/a)^n. An independent calculation
in Python checks the two assumptions used in the score example.

    from fractions import Fraction as F
    for err, size in [("7.740323680041853e-9", 77), ("1.134761409104986e-8", 78)]:
        n = size - 57
        a, b = F("5.444054006637622e-12"), F("7.423493294522808e-7")
        assert (F(err) / a)**32 < (b / a)**n
        assert F(30724, 1030)**32 < F(294917, 1030)**n
        print(n, "of 32")

With exact scores the dominated key can be chosen at slack 1/32,
but never at smaller slack on this two-setting menu. The example
makes no claim about unlisted settings.

The proof imports the definition of [Front](ChoiceBounds.lean#L34)
from ChoiceBounds. The dependency is pinned at revision
8fd47cddef66ac0d5b8f4204adb385c244390504. Use a
checkout containing this supplement as well as that dependency.
With Lean 4.28.0 and compiled Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365, run from the repository root

    lake build Connections.ChoiceBounds
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/ApproximateChoice.lean
