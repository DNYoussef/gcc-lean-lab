# Can a rule choose the chart and step count before scoring?

The rule chose an exact minimum on 182 of 192 trips under the reduced bill
and 83 under the literal bill. The same accuracy test applied to both.
The charge for evaluating a chart changed which answer was cheapest.

The U study uses 48 synthetic power laws, two initial states and both
directions of travel. The method was developed on the older B grid of 256
trips. The U coefficients and inputs changed within that known family.
Trips sharing a law are related observations. Results here cannot establish
transfer to a new family or a rate of success on future data.

## What was frozen

The [plan](New%20equations/Unseen%20coefficients/Before%20scores.md)
sets the grid, proposal roles and scoring criteria. The
[eight public-edition checksums](New%20equations/Unseen%20coefficients/Frozen.txt)
cover the plan, `recipe.py`, `predict.py`, `audit.py`, `score.py`,
`replay.py`, [Inputs.csv](New%20equations/Unseen%20coefficients/Inputs.csv)
and [Predictions.json](New%20equations/Unseen%20coefficients/Predictions.json).
The predictions specify charts and step counts before observing the U scores.

The later [search and scoring driver](New%20equations/Unseen%20coefficients/solve.py)
was outside those eight pins. The [45-file inventory](Home%20evidence/Portable%20forecast/Files.csv)
covers that driver and its output tables too. Reproducing bytes checks
the recorded versions. It cannot independently date the freeze or confirm
historical review assignments. See the [edition note](../Public%20edition.md).

## Scoring one trip

The recipe proposes at most two distinct charts and predicts the step count
for each. It chooses separately by bill. Both implementations must reach
one part per million relative endpoint error. An exact hit also requires
a minimum modeled price. Tied settings count as hits. The search compares
100 chart pairs over positive whole step counts, using increasing cost
to rule out counts that cannot tie. It never presumes errors decrease.

| Bill | Trips | Exact hits | Other passing choices | Failed tolerance |
| --- | ---: | ---: | ---: | ---: |
| Literal | 192 | 83 | 104 | 5 |
| Reduced | 192 | 182 | 3 | 7 |

Each bill adds 32 times formula size to modeled work for one solve. Literal
charges the coordinate wrapper. The U label `reduced` means
`autonomous_package` in [audit.py](New%20equations/Unseen%20coefficients/audit.py).
It charges the simplified slope and changed maps. If the slope no longer uses
time, it removes five time-stage operations per step. The distinct
`reduced_package` option omits this saving.

Start with the [scored choices](New%20equations/Unseen%20coefficients/Forecasts.csv)
and [all winning ties](New%20equations/Unseen%20coefficients/Winners.csv).
The [price checks](New%20equations/Unseen%20cost/README.md) and
[physical reference](New%20equations/Unseen%20reference/README.md) test
different parts of the scoring. The [miss analysis](New%20equations/Unseen%20failures/README.md),
[alternative step counts](New%20equations/All%20proposals/README.md) and
[comparison with B](Home%20evidence/Shifted%20inputs/Reader.md) use hindsight.
The comparison uses saved B results. It does not rebuild the original B study.

## Two offline checks

Use CPython 3.10.21 with the standard library. See the
[reference Windows build](../README.md#reference-python-build).
Run from this folder. Preserve the original line endings.

```
python -I -S -B verify.py
python -I -S -B verify.py --full
```

The [runner](verify.py) copies only six predeclared files into an empty
temporary folder. It regenerates the inputs, predictions and public-edition
pin list without the scoring driver or outcome data. Look for `RAW_FORECAST_OK`.

The full command repeats that check and runs the
[detached verifier](Home%20evidence/Portable%20forecast/verify.py)
on a relocated copy. Its eleven commands include reproducing 105,341 paired
settings and the three scored CSV files byte for byte. One control removes
a B comparison file. The other changes the later scoring driver.
Expect `PORTABLE_FORECAST_OK 45 files 11 replays 2 failing controls`.
A different platform's math library may change binary64 output.
