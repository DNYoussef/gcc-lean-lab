# Can a pencil rule choose a step count before seeing the answer?

Offline synthetic challenge. Fresh coefficients inside a familiar family. No reserved data, hosted requests, timing or human trial. The rule was developed after inspecting 256 public tasks. We know how to solve these equations analytically. The target is selection under a restricted numerical menu.

Each problem is y' = k x^m y^n. Take the Cartesian product in this order, rightmost changing fastest, numbered from U001.

    p = m+1 in {-1/2, 1/2, 3/2, 2}
    r = 1-n in {-7/6, -3/4, 2/3, 7/5, 8/5, 9/5}
    k in {1/5, 2/5}
    initial y in {7/8, 9/8}
    physical time from 1 to 3/2 or from 3/2 to 1

These 192 cases deliberately vary the initial state, coefficient and time exponent outside the development grid. The two directions share a law. Require positive finite physical solutions. Report any domain failure. Keep every row including failures or abstentions.

## Rules before scoring

Use the current recipe.py with its two allowed proposals, own fixed tie rule and estimated steps. No corrections, reverse lookups, repeated estimates or safety multiplier. Freeze all proposals before scoring. Show ordinary time and state, and each of the two candidate charts when given its true least passing step count, separately as hindsight comparisons. Record the number that survive the chosen accuracy test and the number that select a true minimum including steps for each bill. Full success on any task requires both. Retain ties, count exact optima, misses, abstentions and passes that cost too much. No aggregate cutoff.

Use the existing 10 by 10 charts, explicit midpoint, binary64 literal and simplified kernels from Step sensitivity, unchanged. An eligible setting must simultaneously pass the physical endpoint test under both implementations at one part per million relative error. Extra accuracy after passing earns no credit. Compute the physical reference independently at 90 and 130 decimal digits, using the positive separated solution. Flag any status change or unresolved rounding. Use original price 32 for both the literal and reduced-package bills. No complexity weighting changes.

Compare against all positive integral counts for each bill. Measure from step one upwards, first obtaining at least one feasible incumbent if possible, then stop on a chart's first joint pass or when its next cost strictly exceeds both incumbent minima. Never prune an equal cost. No assumption of monotone accuracy. Check all nominated counts explicitly even if expensive. Allow 10,000 steps per test and a cap of 4,000,000 paired evaluations. Stop incomplete and report any unresolved region if needed. For hindsight counts on ordinary and shortlisted charts, continue those charts to the first joint pass or the same limits separately.

This isolates the predictive selection layer. Exhaustion and mathematical bounds supply the comparison. A two-stage optimizer on this grid, if later explored, has its own budget and must be reported separately. No registration, service or reserved records may be changed.
