# Why keep a setting that never wins?

A guide sees the same measurements in six possible cases. It can suggest
up to five settings before the true case is known. Give it every advantage
afterward. It may try every suggestion and use the best eligible result.
How much can it lose compared with choosing from the whole menu?

Two cases with different winners alone do not settle the question. Five
slots can hold both winners. Even six different winners may share a good
alternative. The useful count is how many cases a single key can cover
at the accuracy of choice you actually need.

## Count the cases a key can cover

For each case, freeze the full-menu benchmark and its scoring scales.
Count a hit when a key is eligible and its score exceeds the minimum by
less than a chosen gap. Include every tied minimum for a positive gap.
If a key can hit at most two of eleven cases, five keys hit at most ten.
Overlap can only make coverage smaller. In at least one case, every
suggestion fails eligibility or loses by at least the chosen gap.

[missed](Regret.lean) proves the counting rule for any decidable hit
test and any finite observation class. The product of list length and
per-key capacity must be strictly less than the case count to draw this
conclusion. A larger product alone does not guarantee coverage.

## An exact example

All seven keys are eligible. Each case has a hidden number from 0 to 5.
Read the following three losses in quarters of the normalized range.
Smaller is better. Score a key by its worst loss, using the sum only
to break ties. Regret here measures the excess of the worst loss alone.

| Key in this case | Error | Work | Size | Worst |
| --- | ---: | ---: | ---: | ---: |
| Matches the hidden number | 1 | 1 | 0 | 1 |
| 6, the compromise | 2 | 0 | 2 | 2 |
| Other 0 or 3 | 4 | 0 | 0 | 4 |
| Other 1 or 4 | 0 | 4 | 0 | 4 |
| Other 2 or 5 | 0 | 0 | 4 | 4 |

The match takes precedence. Every column still has both endpoints, zero
and four. No setting is dominated. Identical triples may share a place
on the frontier. The matching key is the unique winner in each case.
See [frontier](Regret.lean), [levels](Regret.lean) and [best](Regret.lean).

To lose strictly less than one quarter, a suggestion must match the
hidden number. Each key hits at most one case. The theorem
[five](Regret.lean) therefore forces a miss somewhere. Yet [fallback](Regret.lean)
shows that key 6 alone limits regret to one quarter. In fact,
[guarantee](Regret.lean) proves the exact rule for lists of at most five.
They can meet that inclusive bound in every case if and only if they
include key 6. A nonempty list made solely of past winners loses three
quarters in a case whose matching number it omitted.

This is a constructed score table. It gives no frequency estimate or
physical error guarantee. The list is fixed across cases because the
guide receives identical inputs. Additional features or adaptive choices
after seeing trial results can distinguish cases. The argument does not
bound their performance or the cost of running the suggestions.

From the repository root with Lean 4.28.0 and dependencies installed
at the lockfile revisions, including Mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365, run

    lake build Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Fin
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Regret.lean
