# When can you recommend a setting without trying its rival?

There are **exactly two settings in the entire menu**. A has passed.
Both settings' work and size are known. B could fail or pass with any
admissible error, including the scoring floor. Give B its best error.

- If A wins or ties, you can recommend A. Otherwise you need more
  information. This is [one](TwoSettings.lean#L96).
- If you must report every balanced winner, you can stop with A alone
  exactly when it wins strictly. A tie could disappear if B failed.
  See [alone](TwoSettings.lean#L113) and [tied](TwoSettings.lean#L61).
- If neither passes, abstain. [abstain](TwoSettings.lean#L79) proves
  this is the only way both selections fail.

## Count the losses by hand

Reject malformed inputs first, then apply the raw error limit. For passing rows replace
errors below the floor by the floor. Minimize scored error, work and
size. Use only undominated rows. A dominated rival cannot win the
two-row comparison, as [frontier](TwoSettings.lean#L54) verifies.

On the frontier, scale each column from zero to one using its own
extremes. A constant column gives zero. With two rows, the worse
entry gets one and the other gets zero. Minimize the worst of these
three numbers, then their sum. Break remaining ties by smaller work,
then size, then scored error. Keep all identities still tied.

Use [countRule](TwoSettings.lean#L45) to count strict losses instead. A row with zero
losses also has worst score zero. Every other row has worst score one.
So the count and the same tie breakers suffice. Worsening B's error
cannot increase A's loss count or decrease B's, and can only favor A
in a final error comparison. A valid row above the limit drops out. Conversely, B at
the floor is itself an allowed outcome.

Try A at the floor with work 1 and size 2, against B with work 2 and
size 1. At best B ties on the counts and loses on work. A is the sole
balanced winner even though a passing B still belongs to the frontier.

## Why a third setting matters

Suppose all passing errors equal the floor. Use work and size pairs
A (1, 3), B (2, 2), C (4, 1). With C absent, A beats B on work after
a tie on the counts. A also beats C in isolation. Yet when all three
pass, [tradeoffs](TwoSettings.lean#L150) checks that none dominates
another. Work on a base-two log scale is 0, 1, 2. The normalized losses
of B are zero, one half and one half. A and C each have a worst loss
of one. [switch](TwoSettings.lean#L158) verifies the exact rational
comparison. C loses but changes the range. This example also rules out
testing each unread card separately against A.

## Scope and replay

The reference rule is the logged balanced branch of the archive file
`Equation atlas - verified run/Ranking/rank.py`,
line 10, `_front` and `_compromise` on lines 17-67 and the `balanced`
entry returned by `rank` on lines 70-87, with file SHA256
`effcae4fdc794207d3b0dcb891f183c6fe3b1c94b11f98ce017b27b419efa74c`.
The default raw limit is 1e-6 and the scoring floor is 1e-13. Work
must be positive. The script uses base-ten log error, base-two log
work and unlogged size. This identifies the convention. The proof
requires only Lean's standard library.

[score](TwoSettings.lean#L13) maps an absent B or a valid error above
the limit to `none`. A caller can omit an unsuccessful solve before
ranking. Passing a malformed row, such as a nonfinite error, to
`rank.py` raises `ValueError` and lies outside this proof. A must be
the result of applying `score` to a passing input at the same floor
and limit. Both stopping theorems require that evidence. Even when the limit is
below the floor, raw zero passes and scores at the floor.
The two-row proof uses ordered
natural levels, preserving comparisons and ties within each column.
For an exact real comparison, rank the finitely many levels involved
in that comparison, including zero, floor and limit for error.
Strictly increasing transforms preserve these orders. The proof does
not verify a numerical solver or floating-point implementation. Rounded
logs can merge distinct levels. With three or more rows even exact
ordering can lose the spacings needed for normalization. The example
therefore uses actual shifted log coordinates and rational arithmetic.

With Lean 4.28.0 run from this directory

    lean -j1 -DwarningAsError=true TwoSettings.lean

For a negative control, use a scratch copy with only the definition of
`Three.a` changed from `Card.mk 0 0 3` to `Card.mk 0 1 3`. Now B
dominates A. The command above must fail at `decide` in `tradeoffs`.
