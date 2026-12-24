# Four pencil decisions before comparison

This is one AI reading of the written instructions, using calculator arithmetic.
I read the design and four specified inputs, the Pencil decisions page, the
Guide by equation and Steps by hand prose and the earlier Steps by hand plan.
I did not read the new recipe, proposals or solver measurements. I already
knew the earlier benchmark's billing convention. This is not an independent
human trial. These are predicted choices, not measured winners.

## My nominations

| Row | Time power | State power | Chart | Steps | Literal bill | Reduced bill |
|---|---:|---:|---:|---:|---:|---:|
| U001 | -1/2 | -1 | 21 | 2 | 637 | 184 |
| U065 | 1/2 | 1 | 45 | 3 | 393 | 127 |
| U129 | 3/2 | 2 | 67 | 2 | 637 | 184 |
| U192 | 2 | 2 | 77 | 14 | 1165 | 292 |

Both bills nominate the same row each time. No bill tie occurs. The
two allowed state candidates coincide on U065.

## My calculator card

1. Add one to the time exponent m for the clock p. Subtract the state
   exponent n from one for r. For each menu state power q, compare the
   magnitude of (q-r)(5r-4q). Its roots are r and five quarters of r.
   Outside the two roots the magnitude grows with distance from them,
   so checking the neighbors and every label between the roots suffices.
   Give ordinary state priority on ties. Also consider ordinary state
   as a second candidate. Count log as zero.
2. Calculate the signed drive S = k (b^p - a^p)/p. Divide by y0^r for Z.
   Check A = 1 + r Z is positive. All four clocks have nonzero p. All
   four intervals and initial states are positive, and every A below
   is positive. The exact transformed quantity y^r moves monotonically
   between positive endpoints. No trial midpoint stages were evaluated.
3. Set C = (q-r)(5r-4q)/24. Take the square root of a million times
   abs(C Z^3/A^2) and round upward. At the second cancellation use the
   cube root of a million times abs(r^3 Z^4 (1+A)/(1024 A^3)) instead.
   Do not round the displayed intermediates when taking the ceiling.
4. Use the price 32 per size unit. Here every clock is a changed power.
   Each literal program costs 5 + 44 N and has size 8 for ordinary state
   or 17 for changed power state. Each reduced slope is a nonunit factor
   k q/p times the transformed state to the power 1-r/q. All seven
   candidate slopes cost two operations. None requires time stages.
   Reduced work is 4 + 9 N for ordinary state, 6 + 9 N otherwise. The
   corresponding complete sizes are 3 and 5. The chart number uses
   time first, with the menu order given in Guide by equation.

## U001

The rate is one fifth times x^(-3/2) times y^(13/6). Travel from 1 to
3/2 with initial state 7/8.

- p = -1/2 and r = -7/6. The two roots are -7/6 and -35/24. At q = -1
  the product magnitude is 11/36, versus 65/36 at -2. Keep -1 and 1.
- S = (2/5)(1 - 1/sqrt(1.5)) about 0.073401368. The clock decreases
  but its derivative is negative too. Divide by 1.168576831 to get
  Z about 0.062812616. A is about 0.926718615.
- At -1, C = -11/864. The square root of 3.673870 is 1.916734, giving
  2 steps. Literal 93 + 544 = 637. Reduced 24 + 160 = 184.
- At 1, C = -767/864. The square root of 256.168951 is 16.005279.
  This requires **17**, not 16. Literal 753 + 256 = 1009.
  Reduced 157 + 96 = 253.

## U065

The rate is one fifth times x^(-1/2) times y^(1/3). Travel from 1 to
3/2 with initial state 7/8.

- p = 1/2 and r = 2/3. Roots 2/3 and 5/6 lie between labels 1/2 and
  1. Both give magnitude 2/9. The exact tie goes to ordinary state.
  The second nomination would repeat the same calculation.
- S = (2/5)(sqrt(1.5) - 1) about 0.089897949. Divide by 0.914826428
  to get Z about 0.098267765. A is about 1.065511843.
- C = -1/108. The square root of 7.739144 is 2.781932, giving 3 steps.
  Literal 137 + 256 = 393. Reduced 31 + 96 = 127.

## U129

The rate is one fifth times x^(1/2) times y^(-3/5). Travel from 1 to
3/2 with initial state 7/8.

- p = 3/2 and r = 8/5. The second root is 2, a menu label. Keep 2 and 1.
- S = (2/15)(1.5^(3/2) - 1) about 0.111615641. Divide by 0.807630822
  to get Z about 0.138201314. A is about 1.221122103.
- At 2 the cubic coefficient vanishes. The **cube root** of 1.779934
  is 1.211903. Take 2 steps. Literal 93 + 544 = 637.
  Reduced 24 + 160 = 184.
- At 1, C = -1/10. The square root of 177.018368 is 13.304825,
  giving 14 steps. Literal 621 + 256 = 877. Reduced 130 + 96 = 226.

## U192

The rate is two fifths times x times y^(-4/5). Travel backward from
3/2 to 1 with initial state 9/8.

- p = 2 and r = 9/5. The two roots are 9/5 and 9/4. At 2 the product
  magnitude is 1/5. At 3/2 it is 9/10 and at 3 it is 18/5. Keep 2 and 1.
- S = (1/5)(1 - 1.5^2) = -1/4. Divide by 1.236159584 for Z about
  -0.202239260. Keep that sign to obtain A about 0.635969331.
- At 2, C = 1/120. The square root of 170.428732 is 13.054836,
  giving 14 steps. Literal 621 + 544 = 1165. Reduced 132 + 160 = 292.
- At 1, C = -1/6. The square root of 3408.574640 is 58.383000,
  giving 59 steps. Literal 2601 + 256 = 2857. Reduced 535 + 96 = 631.

## What I had to supply

The printed example uses ordinary time. The reviewed pencil pages do not
give a full price table for a changed clock. I used the preexisting Step
sensitivity conventions named in Before scores, from prior knowledge of
the public costs, without looking up these tasks. Someone handed just the
pencil pages would need those extra charges to reproduce the bills.

The prior plan mentions exact rational comparisons outside log charts.
Fractional powers of the new starting values and endpoints can be
irrational. The estimates here are approximate calculator results with
exact rational comparisons of state scores. They are well separated from
the integer cutoffs at the precision used. The closest is U001 ordinary.
