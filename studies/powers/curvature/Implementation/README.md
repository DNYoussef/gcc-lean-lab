# Rounding in the two V001 midpoint kernels

All quantities below compare the computer output with the **same exact-arithmetic midpoint method at the stated step count**. The truncation error of that method relative to the ODE solution is a separate quantity. The comparison covers charts 86-89 and 96-99 at each count from 1 through 128.

## What is executed

The physical problem starts at x = y = 1, ends at x = 4/3 and has slope x^(-3) y^(19/10)/6. Write t = x^p and z = y^q, with p either 3 or 4 and q one of 3/2, 2, 3 or 4. Both kernels carry z. Their exact slope at positive t,z is

    F(t,z) = (q/(6p)) t^(-1-2/p) z^(1+9/(10q)).

The literal kernel in Unseen coefficients/score.py inverts t and z, applies the physical slope, multiplies by q*y^(q-1) and divides by p*x^(p-1). It decodes at the end of every step, but that decoded y never feeds the next step. The reduced kernel in replay.py uses the explicit time-dependent monomial compiled by solve.py from rational coefficients. It decodes only at the end. Both compute the first time as start + i*h and the midpoint time as start + (i+0.5)*h. Both form the middle state using (h/2)*slope, then add h times its slope to the carried state. Rounded parameters include 4/3 and, in the literal kernel, 1/6 and 19/10.

## Certificate for the binary64 outputs

The checker uses outward rational bounds on the *ideal* midpoint step. It computes every needed rational power by an integer root and checks the resulting lower and upper powers by integer multiplication. For the interval of possible states the slope increases in z. Time is a known positive rational at both stages. Multiplication and addition use positive factors with endpoints rounded out on a grid of spacing 1e-21. The final inverse is also increasing. Each regenerated binary64 endpoint is compared as an exact rational to both bounds of the ideal physical endpoint. This comparison needs no accuracy assumption on the binary64 power function that produced those numbers.

Across all 1,024 settings the maximum certified absolute discrepancy is below 1.097e-15 for each implementation, attained as an enclosure upper bound at chart 96 with 115 steps. The widest physical endpoint enclosure is 8.8e-20. The largest certified upper bound on any ideal carried or middle state is below 1.181.

The public [grid evaluator](../../grid/verify.py) regenerates both kernel outputs for exactly these 1,024 chart/count settings. The enclosure calculation is independent of those kernels. A separate optional mode compares both regenerated numbers bit for bit with each historical row and first verifies the complete compressed ledger against its previously published digest. A standalone run checks the mathematical error bound without claiming to have inspected that ledger.

## Conditional bound for another execution

Assume normal binary64, round-to-nearest with unit roundoff u = 2^-53 for rational input conversion, elementary arithmetic and casts. Assume each positive-base power used here differs from the exact power of its supplied binary arguments by at most 4u relative, and powers of base one return one exactly. Assume operations follow the written evaluation order and no intervening overflow, underflow or domain error. All data and intermediates here have ordinary finite scales. The following allowances include the difference between the rounded inputs and the original rational inputs. The power-function assumption is an explicit condition, not a Python accuracy guarantee.

1. The certified ideal mesh and midpoint states are between 1 and 1.5. Use the larger tube 0.99 <= z <= 2, 0.99 <= t <= 3.2 for perturbations. There the monomial has absolute value below 1, absolute state derivative below 1, and absolute time derivative below 2. These follow by substitution of q/(6p) <= 2/9, state power <= 1.6 and absolute time power <= 5/3. The ideal transformed span is at most 175/81 < 2.17.
2. Allow a log error of 2u for each rounded positive elementary result and 8u for each positive power result. Raising the rounded 4/3 to p introduces at most 16u in its log, or 60u in the final clock. Subsequent subtraction of 1 and division by N give an absolute step error below 80u/N. In forming either stage time the multiplier is at most N and exactly representable, giving absolute error below 100u including multiplication and final addition.
3. At fixed binary stage arguments, allow 256u in the log of either computed slope relative to the displayed ideal slope. For the literal kernel each inverse exponent differs from its exact reciprocal by at most 2u absolute. On this tube both absolute input logarithms are below 1.2. Including the power result gives each inverse at most 12u log error. The two x factors have total absolute exponent at most 6, and the two y factors at most 5. The rounded 1.9 adds at most 2u times the absolute log of computed y, which is below 1. Four more power evaluations add at most 32u. The rounded k and six remaining products or divisions add at most 14u. Their sum is below 256u. For the reduced body the coefficient and two multiplies add 6u, its two exponent roundings contribute less than 5u, and its two powers add 16u. Since the true slope is below one, either resulting absolute slope error is below 400u.
4. Compare one computed step with an ideal step from the *same carried state*. Including the time error, the first slope differs by at most 600u. The middle state differs by at most 750u: multiply 600u by at most 2.17/2, include half the step error, and round the product and addition. The second slope error is at most 1350u (400u from the kernel, 200u from time, 750u from the middle state). The defect in the full update is below 3100u/N + 10u. The step-weighted part covers the second slope and the step error. The remaining allowance covers rounding the final product and carried addition.
5. At exact step length h the midpoint map is Lipschitz with factor at most 1+h+h^2/2 on the states used, by the state derivative bound at both stages. Over N steps the product is below exp(2.17+2.17^2/2) < 100. The initial state is exactly 1. Thus every carried error is below 100*(3100+10*128)*u. This argument stays inside its tube by induction: if the prior carried error is below 1e-8, the ideal midpoint from that perturbed state differs from the certified midpoint by at most (1+h/2)*1e-8. Including 750u leaves ample room inside the tube. The new carried bound is again below 1e-8. The same reasoning bounds the segment between the two states used for the Lipschitz comparison.
6. The exact q-th-root decoder has derivative below 1 on this tube. Reciprocal-exponent rounding and the final power together add less than 24u absolute in y. The resulting absolute physical-output error is below 5e-11, or **0.00005 ppm** relative to the ideal numerical endpoint or to the exact physical target, both at least one. This is a conservative budget for each implementation. The worse of the two absolute physical endpoint errors inherits this allowance by the triangle inequality.

## Replay

Use Windows CPython 3.10.21 and its standard library. From this folder run

    python -I -S -B check.py
    python -I -S -B check.py --plant

The first command checks the public kernel and input pins, rejects a one-bit alteration in the archive comparison control and prints KERNEL_ENCLOSURE_OK. The second adds 1e-7 to a computed endpoint and must reject it. The calculation covers eight charts on V001 at counts 1 through 128.

If you already have a historical reader containing New equations/Full V frontier/Cells.csv.gz, its separate comparison is optional.

    python -I -S -B check.py --reader "path/to/reader"

Only that invocation can print ARCHIVE_PAIRS_MATCH. The archive itself is not distributed here. The default uses the sibling grid, clocks and forecast directories.
