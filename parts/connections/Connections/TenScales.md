# Why ten sets of scales are necessary

Can several questions share the same three increasing curves for error,
work and size? Score each setting by its worst transformed loss. Require
each recorded choice to beat every other eligible key strictly. For the
ten questions here, the box argument below shows that no two can share a
set of curves. The collection must therefore contain at least ten rules.

## Check one pair

The [chosen](TenScales.lean#L21) entries and the
[rival](TenScales.lean#L36) entries give the obstruction. Error is in parts per
million, rounded here for display except for R008 key 3, which shows the
scoring floor. Work and size are numerical charges.

| Question | Key | Role | Error | Work | Size |
| --- | --- | --- | --- | --- | --- |
| R008 | 2 | chosen | 0.315398 | 27 | 23 |
| R008 | 3 | rival | 0.0000001 (floor) | 36 | 23 |
| R022 | 17 | chosen | 0.092364 | 54 | 59 |
| R022 | 1 | rival | 0.125769 | 46 | 52 |

Take the larger chosen loss in each column. Both rivals fit within those
three limits. Increasing curves preserve each comparison, so neither rival
can score above the worse of the two chosen scores. That worse choice
therefore fails to beat its own rival strictly. Equal chosen scores have
the same problem. This is the [box bound](TenScales.lean#L155).

[All 45 pairs](TenScales.lean#L132) have witnesses in both directions, so
the box argument rules out sharing for every pair. The linked
[lower bound](TenScales.lean#L170) uses that step inside its proof. What it
states is the consequence: if one rule from a finite collection is assigned
to each question, the collection must contain at least ten rules.
The score can take values in any common linear order.

## When the sum matters

The theorem assumes strict increase on sets containing all levels in
the ten choices and 90 rival slots. For strict wins, the proof uses only
weak monotonicity there. A separate hand check shows why R008 and
R022 still conflict under strictly increasing curves even if ties are
allowed.
Each rival lies strictly below the two-choice limit on every axis.
Its maximum must therefore be strictly smaller than the larger chosen
maximum. This strict comparison comes from the table. The Lean box
bound allows equality.

Some pairs behave differently. Look at R008 and Q009, menus 0 and 2.
Keep error in parts per million and size unchanged. Charge one tenth
per work unit for the first 36 units, then one hundred-thousandth per
additional unit. All three curves increase strictly. Size supplies the
largest score for each of these four entries. Within each comparison,
the maxima tie. A smaller sum then selects both nominated keys.

- In R008, key 2 saves 0.9 in work score against key 3 and pays less
  than 0.316 extra in error. Both sizes are 23.
- In Q009, key 11 saves over 0.145 in error against key 10 and pays
  8192 / 100000 = 0.08192 extra in work score. Both sizes are 28.

This hand calculation covers those two comparisons only. It illustrates
why the ten-label argument cannot simply be applied to a maximum followed
by a sum. It does not establish feasibility for the remaining rivals.

## Where the rows come from

The rows come from an unpublished data table of the author's. Every row
used is reproduced in the Lean file, in `chosen` and `rival`. The exercise
behind the table selected a balanced setting separately per question using
normalized losses on the passing frontier and secondary comparisons to
resolve ties. Here those choices are fixed targets.
This asks a different question about reproducing them by a strict maximum
rule alone. The theorem requires strict wins.

Each [row](TenScales.lean#L17) records a zero-based setting key local to
its question, relative error, scheduled work and size. The transcription
check recomputed the selected keys and checked validity and the one part
per million cutoff against the recorded tables. It floored decimal errors
at 1e-13 and multiplied by 10^30 to give exact integers, preserving the
order and ties of the floored binary64 readings. The 90 directed rival
slots reuse rows. There are 52 distinct question and key pairs in total.

The transcription check is external to these two files and needs the
unpublished table, so a reader cannot repeat it. The replay below does not
reproduce it. Lean checks that each rival has a different key from its own
menu's choice, verifies the closed-box inequalities on the embedded
integers and derives the lower bound from strict wins.
It does not certify the numerical solves, transcription, historical
ranking or sufficiency of ten rules on the full exercise.
For the listed rivals alone, a separate check outside Lean shows that ten
rules do suffice. Each rival has a larger loss than its own menu's choice
on some axis, so subtracting that choice's losses gives a working rule for
each menu.

## Earlier work

Gil Kalai, Ariel Rubinstein and Ran Spiegler,
[Rationalizing Choice Functions by Multiple Rationales](https://doi.org/10.1111/1468-0262.00382),
Econometrica 70(6), 2002, pp. 2481-2488, ask how few strict orders
explain a set of choices when each menu may use any one of them
(section 1, pp. 2481-2482). The count here is of the same kind, but it
answers a different question and does not use their results. They
suppose the choice is known for each nonempty menu that N alternatives
allow, and any strict order may serve. When N is at least two, N - 1
orders always suffice (Proposition 1, p. 2483), and the share of choice
functions that need fewer tends to zero as N grows (Proposition 2,
p. 2483).

Here only the listed comparisons from ten questions are used, and every
rule must be the maximum of three increasing scales. That condition
carries the proof. A separate check of the listed rows, outside Lean,
shows that no choice has the same three losses as any listed rival. So a
single order free to rank the ten choices first would meet every listed
comparison.

## Replay

From the lab root with its pinned Lean 4.28.0 and Mathlib dependencies,
run these commands.

```text
lake build Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Fin Mathlib.Order.Monotone.Basic
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/TenScales.lean
```

In separate scratch copies, change the R008 rival against R022 from key
3 to key 2, or replace just its error integer with `(10^39)` including
the parentheses. Each edit should fail at `decide` on line 135. The
first loses distinctness and the second exceeds the box. The finite
proof uses ordinary kernel reduction.
