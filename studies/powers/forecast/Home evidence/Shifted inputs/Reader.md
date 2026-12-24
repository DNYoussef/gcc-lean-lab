# The clock accounts for all 109 literal misses

**The shifted equations still passed often. They changed which passing answer was cheapest.** The two candidate state charts always share a clock chosen to remove the explicit time factor. On the shifted inputs that clock appeared among the cheapest literal answers on only 83 trips. The rule won all 83. Giving it perfect counts on its two charts cannot recover any of the other 109.

## What changes when we give the rule better information?

All rows use the same one-part-per-million requirement in both implementations, all positive whole counts, 100 chart pairs and price 32. A hit includes any tied setting with the right chart and count. Each column after Pass counts trips with at least one price winner in the indicated set. The last three columns use hindsight.

| Inputs and bill | Trips | Pass | Exact hit | Chosen chart, any count | Either chart, any count | Any state on prescribed clock |
|---|---:|---:|---:|---:|---:|---:|
| Original B, literal | 256 | 256 | 181 | 182 | 182 | 195 |
| Original B, reduced | 256 | 256 | 246 | 247 | 247 | 250 |
| Shifted U, literal | 192 | 187 | 83 | 83 | 83 | 83 |
| Shifted U, reduced | 192 | 185 | 182 | 187 | 189 | 189 |

For the reduced U bill, five misses used a winning chart with the wrong count, two had a winning alternative on the shortlist and three needed a different clock. All 192 trips received proposals. The [design](../../New%20equations/Unseen%20coefficients/Before%20scores.md) froze the U proposals before scoring. B supplied the development examples. This is a retrospective explanation of the comparison.

## Why a longer calculation can cost less

Every U prescription uses a changed power clock. The literal bill charges it eight size points. Ordinary time costs zero and log time costs five and also saves six work units per step. Of 109 literal misses, 39 required ordinary time and 42 log time. Another 28 used a different power at the same time-size charge. Calling every alternative a cheaper clock would overstate the result. In the reduced model, canceling the explicit time dependence can remove operations on every step.

**U003.** The prescribed inverse-square-root clock and reciprocal state take four steps. Log time and ordinary state take ten. Both qualify. Under the literal bill four steps cost 181 work plus 32 times 17 size, or 725. Ten cost 385 plus 32 times 5, or 545. Under the reduced bill those same settings cost 42 plus 32 times 5, or 202, versus 204 plus 32 times 6, or 396. [Recorded winners](../../New%20equations/Unseen%20coefficients/Winners.csv) and [charge definitions](../../New%20equations/Step%20sensitivity/Kernels/audit.py).

## Ties and paired trips

Five U literal tasks each have two winning settings. U016, U017 and U018 exchange work for size at an exact price tie. In U016, 137 work and 17 size tie 233 work and 14 size at 681. U039 and U188 duplicate the same work and size. No U reduced task ties. The bills' winning sets are identical on 79 trips, overlap on five and are disjoint on 108. On B the literal and reduced bills have five and eleven tied tasks respectively. Only one reduced tie has distinct cost pairs. These statements ignore surplus accuracy after qualification.

A law means the same multiplier and both exponents. Pair directions only at the same starting state. B has 128 laws, one starting state and 128 pairs. U has 48 laws, two starting states and 96 pairs. Reversing travel restarts the same initial state. The paired rows are related observations.

| Inputs and bill | Hit both directions | Hit one | Hit neither | Laws hitting every trip |
|---|---:|---:|---:|---:|
| B literal | 77 | 27 | 24 | 77 of 128 |
| B reduced | 120 | 6 | 2 | 120 of 128 |
| U literal | 30 | 23 | 43 | 10 of 48 |
| U reduced | 86 | 10 | 0 | 39 of 48 |

## What remains testable

The multiplier, starting state and exponent mix changed together. These numbers cannot isolate any one input's effect. A testable expectation for a separately frozen set is that the prescribed clock will exclude more literal winners than reduced winners. Compare the two exclusion shares on matched laws, retaining every tie. Equal or reversed shares would contradict that expectation. No new chart rule was selected here.

[Comparison.csv](Comparison.csv) lists both bills for every trip. Winner entries give zero-based chart index followed by steps. Run python -I -S -B check.py here with Python 3.10.21 and the original public tables in place. The [checker](check.py) reuses the two study records and cost formulas. It performs no new solves.
