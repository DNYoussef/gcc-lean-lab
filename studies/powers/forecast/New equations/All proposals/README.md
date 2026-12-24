# What would perfect step counts change?

The frozen rule selected an exact global minimum on 83 of 192 cases
under literal accounting and 182 under reduced accounting. Keeping the
selected chart and using its true first passing count gives 83 and 187.
Knowing the better chart on the shortlist as well gives 83 and 189.
These are separate hindsight comparisons.

| Chart or rule | Literal hits with first passing count | Reduced hits with first passing count |
| --- | ---: | ---: |
| Ordinary time and state | 12 | 1 |
| First proposal | 74 | 163 |
| Second proposal | 32 | 58 |
| Chart selected before testing | 83 | 187 |
| Best of the two proposals after testing | 83 | 189 |

Each row uses the same 192 equations. The first proposal uses the
leading-error rule for the state. The second uses ordinary state.
Both use the transformed time. On 32 equations the two roles coincide.
Do not add the hit counts down the table.

## How to read Candidates.csv

There is one row per equation and distinct chart. The first, second,
and both labels cover 352 proposals. A both row serves both roles.
Another 192 rows use ordinary coordinates as chart 55. Their proposal
fields are blank since the rule did not nominate them. Step difference
means proposed count minus actual first passing count. Positive means
extra steps. A pass requires both recorded implementations to meet the
one-part-per-million endpoint test.

The two sets of cost columns use the same definitions.

* Selected marks the chart chosen by that bill before testing.
* Minimum is the global minimum across all charts and positive counts.
* Proposed uses the frozen step estimate. First uses the least passing
  count on this chart. Work is the modeled operation count. Bill adds
  32 times formula size. A proposed bill is the nominal price even
  when the accuracy test fails.
* Hit counts any exact global minimum including a tie. Extra is bill
  minus minimum. Regret divides extra by minimum. The fractions are exact.
  Failed proposals have no eligible cost comparison, so extra and
  regret are blank. A zero means an actual minimum.

For example, U001's second proposal uses 17 steps and passes. Its first
pass was 16. The reduced bill falls from 253 to 244, still above the
global minimum of 184. Its first proposal hits 184 at two steps.

Summary.csv compares first, second, ordinary, selected and shortlist.
Shortlist compares the lower first-pass bill across both roles and
counts the equation once even in a tie. Candidate rows retain all ties.
Each summary has a denominator of 192 for hit, miss and costly-pass
counts. Means and maxima of relative regret use passing cases only.

## Offline check

Keep this folder next to Unseen coefficients and Unseen cost. From
this folder run the following with standard Python 3.10 or newer.

    python -I -B report.py

The checker reproduces both tables from frozen inputs, proposals and
recorded pass decisions. It verifies every earlier count for each
reported first pass, all minimum-price ties and every unseen tail.
It checks all 384 forecast records, including the ordinary and
shortlist comparisons. It does not evaluate endpoints. The final
line begins with ALL_PROPOSALS_OK.
