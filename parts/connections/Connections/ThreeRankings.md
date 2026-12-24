# Why two rankings cannot explain three choices

Suppose each question may use either of two fixed scores. A score sees
only recorded error, scheduled work and formula size. Lower wins. Whenever
one setting improves any of those losses without worsening another, its
score must strictly improve. Otherwise ties are allowed. There is no
linearity assumption.

Recorded settings for three differential equations already rule this out.
They come from an unpublished data table of the author's. The eight rows
used are reproduced below and in the Lean file. In each pair, both
questions offer a rival that beats the other question's pick. A single
ranking would have to put each pick strictly ahead of the other. With two
rankings and three questions, at least two questions must share a ranking.

## Check the six comparisons

The question labels and integer keys name rows of the unpublished table.
These [eight triples](ThreeRankings.lean#L31-L38) are all the data the
proof uses. They come from valid rows with relative error at most 1e-6.
The error column counts units of 1e-26 after raising smaller errors to
1e-13. D047 key 70 had raw error 1.211406111587452e-16.
Work counts modeled operations, and size counts formula nodes.

| Question | Key | Error units | Work | Size | Role |
| --- | ---: | ---: | ---: | ---: | --- |
| D022 | 162 | 262703108867059000 | 8197 | 83 | Chosen |
| D022 | 11 | 46529278241063993 | 36866 | 55 | Beats D047 pick |
| D022 | 121 | 67511518962720930 | 13316 | 71 | Beats Y018 pick |
| D047 | 25 | 6818600646879782000 | 49155 | 64 | Chosen |
| D047 | 70 | 10000000000000 | 33 | 74 | Beats both other picks |
| Y018 | 681 | 187373764301003900 | 14340 | 75 | Chosen |
| Y018 | 162 | 79639715864516760 | 8197 | 83 | Beats D022 pick |
| Y018 | 11 | 61021479380097450 | 36866 | 55 | Beats D047 pick |

For example, D022 key 162 must tie or beat 121. Key 121 beats Y018
key 681 on every axis. But 681 must tie or beat Y018 key 162, which
beats D022 key 162 on error alone. The cycle returns to the starting
point with a strict improvement.

[clash](ThreeRankings.lean#L23-L28) uses the same order argument as
`Connections.SharedOrdering.twoChoices`. That result takes a supplied
strict relation. Its four-row example uses gains on all three axes.
Here [Better](ThreeRankings.lean#L13-L15) includes the error-only gain.
[Preserves](ThreeRankings.lean#L19-L21) requires a strict drop even
when only one loss improves and the other two stay fixed. A score
that takes the maximum of three increasing axis scores can tie in
that case. The theorem below does not apply to that whole class.
Each displayed cycle still has a strict gain on all three axes in
at least one direction.

[noTwo](ThreeRankings.lean#L70-L84) applies the
[pair exclusions](ThreeRankings.lean#L58-L68) for either assignment of
the first question. One ranking must handle all comparisons for a given
question. The proof uses only the displayed data and necessary winning
conditions. It does not verify the numerical solutions or require the
recorded choices to be unique.

## What would show three suffice?

For a separate finite check, assign each menu with at least one passing
triple to one of three classes and give that menu a positive integer
rank. Within each class, label every passing triple with its menu's
rank. For each chosen passing triple check that no
coordinatewise better or equal triple carries a higher label, and every
strict improvement carries a lower one.

Within each class, score any nonnegative triple by a pair of numbers.
Compare the first number first, then the second, with lower values
preferred. For the first, take the largest label on points no worse
than it, counting equality. Use level zero if none exist. Break level
ties by a second number. Use zero unless the level is zero or a strict
improvement carries the same level. In either exception use one plus
the sum of the three coordinates.

A strict worsening cannot lower the level. If the level stays positive
and unchanged, a point attaining it now strictly improves on the worsened
triple. The worsened triple's second number rises from zero or increases
with the sum. At level zero the sum always applies. Each pick has its own
rank and second number zero. Every alternative reaches at least that rank.

Such a certificate would show that each pick wins or ties among the
passing rows of its own menu. Menus without a pass stay unassigned.
The Lean result proves the lower bound only. Choosing a class for a
new equation before solving is a separate task.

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

Here only three questions are recorded, a pick may tie, and every score
must respect improvements in the three losses. The last condition carries
the proof. A separate check of the listed rows, outside Lean, shows that
the eight triples are all different. So a single order free to rank the
three picks first would meet every comparison used here.

## Replay

From the repository root with Lean 4.28.0 and the pinned packages, run

    lake build Mathlib.Order.Basic
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/ThreeRankings.lean

In a scratch copy change Y018 key 162's error to 262703108867059000.
The two triples now coincide. Alternatively change D022 key 11's size
from 55 to 65. Each edit alone should make
[comparisons](ThreeRankings.lean#L40-L46) fail.
