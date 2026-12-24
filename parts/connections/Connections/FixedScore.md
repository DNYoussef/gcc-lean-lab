# When may I drop a loser?

Suppose lower scores are better. A score belongs to its setting, so
deleting a competitor leaves that score unchanged. To report **every
tied winner**, stop once every unread key's best possible score is
strictly worse than a success you have read. Equality is a reason to
keep checking. If all readings failed, this test requires reading
everything before reporting an empty list.

For example, read a success scoring 4. Unread keys have lower bounds
4 and 6. The second can be skipped. The first can join the answer at
4, or fail. Returning the original key alone is safe if you just owe
one winner. It does not settle the list.

## What the proof checks

A key is an identity. A response is failure or a score in any linear
order. [Wins](FixedScore.lean#L9) means a success in the specified pool
that is no worse than any success in that pool. Distinct identities can share a score.
[restrict](FixedScore.lean#L18) preserves exactly these identities when
every excluded success is strictly beaten by a retained success.
[deleteLoser](FixedScore.lean#L51) applies this to one failure or strictly
beaten key. A weak comparison would allow deletion of a tied winner.
The key type itself need not be finite. On infinite menus, failure to
have any minimum can also produce an empty winner set.

[Stop](FixedScore.lean#L71) uses a finite list of queries, possibly
repeated. [stopSound](FixedScore.lean#L76) proves that the observed
winners are exactly the full winners on any completion respecting the
observations and bounds. Correlated responses and loose bounds are fine
for this direction.
If Stop holds with even one unread key, a read success exists. The
finite list then has a minimum, so the full winner set is nonempty.

[exactStop](FixedScore.lean#L114) proves the converse as well. Each
key has its own allowed responses, including failure and the stated
lower bound. Every combination must be possible. If an unread key lacks
strict protection, let every unread key fail. Then change just that key
to its lower bound. It wins in the second completion and fails in the
first. No single list can answer both. The argument needs neither a
continuous interval of scores nor a probability distribution. It can
break if a bound is unattainable or one answer constrains another.

The one-winner example, the remark on what happens when all readings
fail, the remark on weak comparison, the observation about infinite
menus and the nonemptiness argument are paper deductions. The moving-scale example
below is also a hand calculation.

## Applying it to a fixed scale

Here is one mathematical instantiation. Reject invalid readings and raw
relative errors above 1e-6. Floor smaller errors at 1e-13 for scoring.
Use three fixed losses.

- Count doublings of the floored error above 1e-13 and divide by 24.
- Count doublings of positive scheduled work above one and divide by 16.
- Divide the nonnegative number of expression nodes by 64.

Use fractional doublings (base-two logarithms) and allow values above
one. Compare tuples lexicographically by worst loss, sum, work, nodes,
then floored error. Do not include the key in this order. With resources
fixed, raising the error can only worsen or preserve the tuple. The floor
tuple supplies the lower bound. This assumes each key's scheduled work
and node count are known before reading and independent of the response.
In an independent model admitting failure
and a floor hit, both responses required for the converse are available.
Strict improvement in one scored goal with no deterioration elsewhere
strictly lowers the sum without raising the maximum. Hence a passing
minimum is Pareto efficient for the scored goals.

On a finite menu sort by lower tuple, breaking query-order ties by key.
Read until the next tuple is strictly worse than the best success, or
until exhaustion. This reads exactly the keys with bound no worse than
the final best score, or all keys when none pass. Any procedure that
always returns the complete list of tied winners in the independent
model must read these keys on the same instance. Otherwise an unread one fails the strict test,
and an adaptive procedure sees identical replies in the two completions.
These scan and score deductions are applications on paper. The Lean file
proves the abstract certificate and deletion statements, without a
numerical implementation or a timing claim.

## Why moving scales escape the result

Give three equally accurate settings A, B and C work levels 1, 2, 4
and sizes 3, 2, 1. Rescale base-two logged work and raw size separately
between their current minimum and maximum. Score a zero-range goal as
zero. Compare by worst loss, sum, then work. All three survive Pareto
filtering.
With all three, B has worst loss one half while A and C each have one.
Delete losing C. Now A and B have equal worst loss and sum. A wins on
work. B's score changed when C left, violating the fixed-score premise.

## Replay

From the repository root with the pinned Lean 4.28.0 and Mathlib environment
prepared, check the source file before the build, for example with
`sha256sum`. This page describes the
version of `parts/connections/Connections/FixedScore.lean` whose SHA-256
digest is `8c683656fd0104946db2c48aec3036a22b18ef6df055c14063d708f59d9d13c9`.
Run both commands. Expect the second to exit successfully with no output.

    lake build Mathlib.Order.Basic
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/FixedScore.lean
