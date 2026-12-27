# Can the winner survive a change of scale?

When a new tradeoff arrives, the best and worst values can change.
A setting need not win to change the measuring sticks. Sometimes
the uncertainty still leaves enough room to separate all the winners
from every rival.

## A calculation on paper

A setting survives if it is still among the alternatives being compared
once all readings are in. Suppose one loss column already spans 2 through
6 among settings guaranteed to survive. Even with new settings its final
range stays inside 0 through 10. Lower is better. A protected value of 3 can
score at worst 3/6, or one half. A rival valued at least 7 can score
at best (7 - 2)/(10 - 2), or five eighths. If the protected setting's
other losses are at most one half after normalization, this rival
cannot win on the worst loss.

Combining the largest numerator and smallest denominator separately
would give 3/4 for the protected point. Combining the smallest numerator
and largest denominator would give 5/10 for the rival. Those intervals
overlap. The same left endpoint appears twice in each fraction.
Respecting that dependence gives the stricter comparison above.

## What must be known

For each column the [Band](MovingScale.lean#L20) lists six ordered values.

    left <= lo <= a <= b <= hi <= right

The final minimum and maximum are lo and hi. The protected inner range
is a through b. The outer limits are left and right. A point x in the
final range has loss (x - lo)/(hi - lo), or zero for a constant column.

- [scaleUpper](MovingScale.lean#L33) applies when x is at most b. Use
  (x - left)/(b - left), capped at one. Use zero if b equals left.
  In that case x and lo both equal left.
- [scaleLower](MovingScale.lean#L62) needs only a lower estimate v of x.
  Use (v - a)/(right - a), raised to zero if negative. Use zero if
  right equals a. The rival might be below a.

The next two sentences are paper deductions that explain the formulas.
For a nonconstant interval, moving the left endpoint rightward or the
right endpoint rightward can only lower a fixed point's relative
position while the point remains inside. For the lower bound, if v
lies below the inner minimum there is no positive guarantee. The Lean
proofs also cover a final constant column and an inner range of zero width.
Do not apply the upper formula to an arbitrary future point above b.

## Certifying every tied identity

A key is the name of one setting. Use three
[Column](MovingScale.lean#L92) records on the final surviving keys.
These could be logged scored error, logged work and expression size.
First minimize the worst normalized loss. Then compare a linearly
ordered secondary score, for example the sum followed by work, size
and scored error. [Winner](MovingScale.lean#L110) keeps complete ties.

Take one protected representative whose value is at most b in each
column. Calculate its largest upper bound across the three columns.
For each rival outside the proposed list, calculate its largest lower
bound. If the representative's number is strictly smaller
than each rival's, and all listed keys match the representative
on every column and secondary score,
[allWinners](MovingScale.lean#L117) proves that the list is exact.
Equality of worst losses alone cannot settle the secondary comparison.
An exact clone outside the list would prevent a strict gap.

A completion is one way the missing readings could turn out, together
with the settings that then survive. The theorem applies to one
completion at a time. To stop before all readings arrive, fix one
proposed list and show that every hypothesis holds for it in every
allowed completion:

- the six values of each column are in order, and every surviving key's
  value lies between lo and hi;
- the representative's value is at most b in each column;
- every listed key matches the representative on all three values and on
  the secondary score;
- every surviving key has a lower estimate in each column that is at most
  its value there (for a listed key the value itself will do);
- the strict gap holds against every surviving key outside the list.

The listed keys must themselves survive. Protected ranges alone are not
enough. If a listed key's secondary score can still change, the winners
can change too.

The following example is a paper deduction, not a Lean result. A setting
is paid for once its reading has been taken. One setting dominates another
if it is no worse on every goal and better on at least one. The frontier
is the set of settings that no other setting dominates. If all future
work strictly exceeds every paid work value, no future key can dominate
a paid frontier key when work is one of the goals. This can protect
the inner range. Merely paying for a setting need not protect it.
An empty frontier needs a separate abstention check.

The Lean file proves real inequalities and the conditional comparison.
It does not establish which keys survive, verify an implementation,
justify rounding near equality or certify a physical solver. A numerical
implementation needs reliable enclosures for transformed values and
arithmetic, or an independent exact comparison.

## Why each condition is needed

The four theorems listed below are in
[MovingScaleNecessity.lean](MovingScaleNecessity.lean). Each gives explicit
columns that satisfy every other hypothesis of allWinners while the
proposed list is wrong.

- Secondary score: in [tie_needed](MovingScaleNecessity.lean#L66) a listed
  key agrees on all three values but has a larger secondary score, and it
  does not win.
- Values: in [value_needed](MovingScaleNecessity.lean#L106) a listed key
  agrees on the secondary score and on two columns but not on the third,
  and it does not win.
- Strict gap: in [strict_needed](MovingScaleNecessity.lean#L133) the two
  numbers in the gap condition are equal, and a key outside the list wins.
- Bound by b: in [bound_needed](MovingScaleNecessity.lean#L160) the
  representative lies above b in one column where b equals left, and it
  loses to a key outside the list.

With the columns of tie_needed and one constant secondary score,
[tie_constant](MovingScaleNecessity.lean#L90) shows that both listed keys
win. So the secondary score alone changed the winners.

The bound by b matters only in that degenerate case.
[allWinners_of_wide](MovingScaleNecessity.lean#L209) reaches the same
conclusion when the representative is required to be at most b only in
columns where b equals left.

## Replay

This page describes the version of
`parts/connections/Connections/MovingScale.lean` whose SHA-256 digest is
`3441cc9147b324ed6cbee6ea3e1d7a8f3e07d52257632cdb071ec070d810508f`.
From the repository root with the pinned Lean 4.28.0 environment, run

    lake build Mathlib.Data.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/MovingScale.lean
