# All eight one-step choices miss on V001

**The returned physical value is below 83/80. Its relative error exceeds
188 parts per million.** This covers charts 86 to 89 and 96 to 99 in
exact real arithmetic, with one explicit midpoint step. No recorded
outcomes enter the proof.

Take y' = y^1.9 / (6 x^3), starting at y = 1 when x = 1 and ending
at x = 4/3. Use time t = x^p for p = 3 or 4. Use state z = y^q.
The argument covers every real q from 1 to 4, including 3/2, 2, 3, 4.

## How far the step moves

The chain rule and the midpoint rule give

    dz/dt = (q/(6p)) t^(-1-2/p) z^(1+9/(10q))
    h = (4/3)^p - 1       a = h/(12p)       B = (1+h/2)^(-1-2/p)
    middle z = 1 + q a
    (final z - 1)/q = 2 a B (1+q a)^(1+9/(10q))

All bases are positive. Only two clock checks are needed.

| p | a | Middle time | Upper bound on B |
| --- | --- | --- | --- |
| 3 | 37/972 | 91/54 | 21/50 |
| 4 | 175/3888 | 337/162 | 1/3 |

Cube both sides for the first B bound and square both for the second.
In both rows, a < 1/22 and 2 a B (1+a) < 1/30. By concavity,
(1+q a)^(9/(10q)) is at most 1 + 9a/10. Thus

    (final z - 1)/q < (1 + q/22)/30.

## How far it would have to move

Put d = 3/80. Reaching physical y = 1+d requires

    ((1+d)^q - 1)/q >= d + (q-1) d^2 / (2(1+d)).

The left side integrates (1+s)^(q-1) from zero to d. Throughout that
interval the integrand's derivative is at least (q-1)/(1+d), since
q-2 is at least -1. Integrate this lower slope starting at height one.

Subtract the step's upper bound from the required lower bound. The
difference is linear in q apart from a constant. It equals 7/2640
at q = 1 and 61/438240 at q = 4, so it stays positive throughout.
Taking the increasing positive q-th root proves the output bound.

The slope of y^(-9/10) is -3/(20 x^3), giving final value 619/640
for that power. By the tangent bound at one, the exact physical answer
(640/619)^(10/9) exceeds 1 + (10/9)(21/619) = 1927/1857. The relative
shortfall therefore exceeds 1 - (83/80)/(1927/1857) = 29/154160.

Run python -I -S -B check.py to verify the rational inequalities.
By q = 5 the two bounds have crossed, so this argument cannot certify that
extension. It says nothing about additional steps or floating-point
roundoff.
