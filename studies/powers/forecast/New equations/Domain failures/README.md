# Why 23 paired trials returned no endpoint

All 23 failures occurred on the first midpoint stage of a one-step backward solve, from 3/2 to 1, with coefficient 2/5. They affect 14 tasks and four charts. The discrete step proposed a negative transformed state, outside the required positive power branch. Both implementations refused to evaluate the second slope. Exact rational-power bounds give the same sign for all 23 midpoints using the original input fractions. The continuous physical solution stays positive throughout each of these intervals.

| Chart index | Time power | State power | Empty trial pairs |
|---:|---:|---:|---:|
| 8 | -2 | 3 | 3 |
| 9 | -2 | 4 | 14 |
| 19 | -1 | 4 | 4 |
| 29 | -1/2 | 4 | 2 |

[Failures.csv](Failures.csv) identifies each trial, the actual binary64 midpoint in each kernel, and outward bounds on its exact-arithmetic counterpart. Divide the two integer bounds by one billion to recover transformed-state units. Even the midpoint closest to zero, U182 on chart 29, is at most -0.001052934. The literal program trips the positive state inverse guard. The reduced program trips its explicit midpoint-domain guard. In both cases the clock midpoint is legal. No endpoint decode, costly second-stage operation or physical singularity caused these failures.

## What was charged

The frozen search charged one paired test for each of the 23 rows and counted one requested step per implementation on each. Tracing the code shows one literal physical RHS call and one reduced slope-body call on every failure, for 23 of each. Across the full file, 105,341 paired tests requested 1,101,482 integration steps per implementation. Each completed step took two slope evaluations. Subtracting the 23 second calls skipped at the failed midpoint leaves 2,202,941 calls per implementation. A paired test, a requested step, and a slope evaluation are different units. The study's fixed formula prices are separate from these counts.

## Replay

Run `python -I -B check.py` with the adjacent frozen `Unseen coefficients` directory. [check.py](check.py) binds the actual solver scripts, inputs and trial log by hash. It runs the two original kernels on each empty row, traces the first failing operation and records the stage call counters. It checks the physical branch and exact stage signs with sign-aware rational intervals, bracketing rational powers between adjacent integer roots. Controls include a healthy update, a negative midpoint on a positive solution and rejection of a genuine physical pole. A receipt is in [Evidence.txt](Evidence.txt).
