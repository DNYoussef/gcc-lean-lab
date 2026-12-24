# Why positive work weights cannot break both ties

Two root-finding questions, R132 and R084, come from an unpublished data
table of the author's. A first fit sorted its questions into nine groups, each
with its own scales for turning error, work and size into scores. These
two share group 1. Each target ties a rival on maximum score.
Can we keep the scores and break both ties correctly with one set of
weights in the sum? **No**, for any positive work weight, even if we
only ask each target to beat or tie its rival on the sum.

## A check by hand

Smaller scores are better. Compare the unweighted maximum of the first
three numbers, then their weighted sum. On equality use fewer scheduled
operations. These pairs never need a later tie breaker. The operations
column gives a count, distinct from the transformed work score.

| Question | Key | Role | Error score | Work score | Size score | Operations |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| R132 | 451 | target | 158472 | 22027608 | 22344552 | 139 |
| R132 | 450 | rival | 11726849 | 20759832 | 22344552 | 105 |
| R084 | 450 | target | 17431920 | 20442888 | 21235248 | 84 |
| R084 | 451 | rival | 158472 | 20918300 | 21235248 | 111 |

Size sets the [tiedPeaks](SumWeights.lean#L41-L44) and cancels from
each sum comparison. Divide all weights by the positive work weight.

- In R132 the target saves 11568377 error points but costs 1267776
  extra work points. It loses equality on operations. Its relative error
  weight must exceed 1267776/11568377, about 0.10959.
  See [r132_iff](SumWeights.lean#L49-L52).
- In R084 the target saves 475412 work points but costs 17273448 extra
  error points. It wins equality on operations. The same weight must be
  at most 475412/17273448, about 0.02752.
  See [r084_iff](SumWeights.lean#L55-L61).

The intervals miss by enough that even allowing both sums to tie fails.
[incompatible](SumWeights.lean#L65-L72) proves that stronger claim.
[noCommonRefinement](SumWeights.lean#L74-L80) covers the stated rule.
Only the work weight needs to be positive. If both error and work
weights are zero, size alone ties both sums within their pairs.

## Where the obstruction ends

[separateWeights](SumWeights.lean#L83-L86) checks two pairwise wins
using different weights. R132 uses unit weights. R084 uses a work
weight of 100 with both other weights one.

Alternatively, refit the scale values and keep unit weights for both
questions. Direct arithmetic on the refitted rows gives tied maxima
within each pair. The R132 sums are 316785528 against 316944000 and
the R084 sums are 293807088 against 293965560, targets first.
[refittedPairs](SumWeights.lean#L98-L100) proves that each target
beats its listed rival.

## Replay

From the repository root with Lean 4.28.0 and the repository's pinned
Mathlib built, run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/SumWeights.lean

All eight rows are in [SumWeights.lean](SumWeights.lean). Lean checks
the comparisons on these constants. Reconstructing scores from errors and
scale tables, or checking all other candidates, requires the unpublished
data. The question labels and keys are that table's own row names.
This result leaves open changes to the maximum rule or to group membership.
