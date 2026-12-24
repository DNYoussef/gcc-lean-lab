# Why seven predictions missed one part per million

This is a retrospective diagnosis of the frozen U grid. Seven problems missed
on the reduced bill. Five of those also missed on the literal bill. Both
implementations missed each selected setting. The forecasts left less than
0.011 ppm of headroom. A leading global term gives no finite error bound.

The signed errors below are numerical divided by true, minus one, in ppm.
Each arrow runs from the forecast count to the first recorded joint pass.
The last column uses the other proposed chart at its own forecast count.

| Case | Travel | Chart | Steps | Leading | Two terms | Recorded | Other chart and steps | Other ppm |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| U041 | forward | 25 | 10 -> 11 | -0.993612 | -1.000636 | -1.000617 | 27 at 3 | +0.545045 |
| U062 | backward | 41 | 3 -> 4 | +0.989238 | +1.008258 | +1.008037 | 45 at 44 | +1.002959 |
| U079 | forward | 45 | 11 -> 12 | -0.994581 | -1.000113 | -1.000074 | 46 at 4 | +0.622606 |
| U094 | backward | 47 | 17 -> 18 | -0.995449 | -1.003038 | -1.002839 | 45 at 76 | +0.992831 |
| U098 | backward | 61 | 3 -> 4 | +0.997868 | +1.004041 | +1.003844 | 65 at 26 | +0.932235 |
| U108 | backward | 61 | 2 -> 3 | +0.990547 | +1.012243 | +1.011954 | 65 at 30 | +0.960697 |
| U152 | backward | 71 | 13 -> 14 | +0.997986 | +1.001925 | +1.001847 | 75 at 109 | +0.993981 |

U062 alone fails both proposals. Its alternate first passes at 45. Each
opposite trip passes with the same chart at its own different forecast count.
Those trips restart at the same initial state. Reversal changes the drive,
the exact terminal state and the integer rounding margin together. Counting
five backward misses cannot isolate a direction effect.

## What was missed in the expansion

For y' = k x^m y^n put p = m+1, r = 1-n. All seven use time x^p
and state y^q with nonzero p,q,r. The normalized exact state
W = (y/y0)^r runs from 1 to A = 1+rZ, where Z = k(b^p-a^p)/(p y0^r).
Take h = Z/N signed and z = h/W. A midpoint step from this state gives
the following log ratio of numerical to exact physical output.

    log(1+q z (1+q z/2)^(1-r/q))/q - log(1+r z)/r
      = C z^3 + E z^4 + O(z^5)
    t = q-r
    C = t(5r-4q)/24
    E = rt(q+r)/48 - q(t^2-rt)/8 + q^2 t/2 - q^3/4 + r^3/4

This follows by binomial expansion inside the first log through cubic
order in the power factor. Multiplying W+r h by the exponential of r
times the defect gives the extra W increment

    r C h^3/W^2 + r(E+r C) h^4/W^3 + O(h^5).

For fixed inputs with W bounded away from zero, all expansions are uniform
for sufficiently large N. The exact W step is translation. Bounded local
increments give total O(h^2) deviation by summation within a compact tube
around the exact segment, which closes the tube estimate for small h.
Replacing numerical by exact W in the increments costs O(h^4) globally.
The left sum h sum W^-2 equals the integral from 0 to Z of (1+r s)^-2
plus h(1-A^-2)/2 + O(h^2). The corresponding integral for W^-3 is
Z(1+A)/(2 A^2). Decoding the final deviation divides by r A up to O(h^4).
Hence the signed relative endpoint error is

    C Z^3/(A^2 N^2) + (E + r C + r C) Z^4(1+A)/(2 A^3 N^3) + O(N^-4).

[Errors.csv](Errors.csv) separates the local fourth coefficient, conversion
into W and left-sum correction in that order. In six cases the local fourth
term alone points toward smaller absolute error. The two propagation terms
reverse that inference. U094 has the opposite pattern. The combined next
term puts all seven on the observed side of the threshold. The difference
from the stored literal value stays under 0.00030 ppm here. This comparison
includes binary64 effects and all omitted terms. It gives no rigorous bound
on either and makes no new prediction claim.

## Count errors and chart errors have different costs

[Prices.csv](Prices.csv) uses work plus 32 times size for one deployment.
An extra step costs 44 literal or 9 reduced on these particular charts.
Recomputing a failed run would incur additional cost. U041 and U079 selected
the unchanged state to save 3 reduced units. Their other nominations already
reach the measured minimum for those 3 extra units. Adding a step instead
costs 6 more than that minimum. For the remaining five, the cheapest repaired
nominee reaches the reduced minimum except U094, where it costs 42 extra.
All five literal misses still exceed the measured minimum after count repair,
by 44, 828, 36, 344 and 88 respectively in table order. U094's chart 58
at five steps wins both bills outside the proposed list. Better step counts
alone cannot recover it.

For future checks, the separated exact endpoint y0 A^(1/r) provides a
cheap independent residual test here. Enclose it with directed rounding and
compare each returned value with the tolerance band for the entire enclosure.
Refine or abstain at overlap. This spends the solve and exploits separability.
A prospective certificate could instead bound the displayed exact local log
defect on an interval enclosing W at each step, accumulate outward-rounded
W increments and check the decoded band. That also requires stage positivity
and explicit floating-point bounds for a machine guarantee. Neither proposal
has been tested as a revision. No blanket extra-step guarantee follows.

## Replay

Run python -I -B check.py beside this note. Its sibling directory Unseen
coefficients must contain Inputs.csv, Predictions.json, Forecasts.csv,
Trials.csv and Winners.csv. The script reads archived hexadecimal outputs,
checks the relevant first-pass prefixes against an 85-digit decimal reference,
uses the recorded opposite-trip flags and winner ledger, and compares both
tables. It never invokes a solver. The reference calculation is high precision
without interval certification. Chart IDs use zero-based time then state
digits in the order -2, -1, -1/2, log, 1/2, 1, 3/2, 2, 3, 4.
