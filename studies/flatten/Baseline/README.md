# The explicit M4 clock has the required derivative

The wide M4 box has times from 1 to 3/2 and states from 1/2 to 13/10. For the exact baseline time change used in the numerical comparison, its derivative equals the positive square root used to set the speed of the clock. The proof also covers every upper state h strictly above 1/2 and at most 13/10. Substituting this result into the oscillatory-clock theorem removes its baseline derivative assumption.

With s = 2x-(1/4+h^2)/2 and d = (h^2-1/4)/2, the clock is

    T(x) = (s J(x) - d^2 acosh(s/d)) / 4
    J(x) = sqrt((2x-1/4)(2x-h^2)) = sqrt(s^2-d^2).

On these boxes s>d>0. With respect to s the square root has derivative s/J, and acosh(s/d) has derivative 1/J. The derivative of the numerator with respect to s is therefore 2J. The factor ds/dx = 2 cancels the remaining denominator. At h = 1/2 the literal formula divides by d = 0. That degenerate box is excluded.

[BaselineDerivative.lean](BaselineDerivative.lean) contains the differentiation and the application. The theorem `wide` establishes the best uniform log-slope error for the explicit wide-box baseline and the full certified amplitude range. It concerns real arithmetic. Finite-precision clock inversion, integration steps and signed endpoint errors still require separate evidence.

## Replay

From this folder run [verify.py](verify.py) with Python 3.10 or newer and
Git. Replace the paths with local files. Use the package index described
in the [Balanced guide](../Balanced/README.md).

```
python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"
```

The checker uses Lean 4.28.0 and Mathlib at
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. It checks the four dependency
hashes and builds [Balanced](../Balanced/Balanced.lean),
[Nonunique](../Nonunique/Nonunique.lean),
[PositiveSlack](../PositiveSlack/PositiveSlack.lean),
[CertifiedClock](../Certified/CertifiedClock.lean) and BaselineDerivative
in a clean temporary directory. The [oscillating clock proof](../Certified/README.md)
takes a hypothesis about the baseline derivative. This module supplies
that hypothesis for the explicit clock on the stated nondegenerate boxes.

The verifier checks the four named axiom reports in BaselineDerivative.
Its negative control doubles the clock but keeps the old derivative.
At time 1 on the wide box, the square of the original derivative is
217/400. Doubling the clock therefore changes its derivative. Look for
`REJECTED_DOUBLED_DERIVATIVE` and `BASELINE_DERIVATIVE_OK`.
