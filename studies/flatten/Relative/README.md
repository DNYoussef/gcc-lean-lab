# Relative slope error on the wide M4 rectangle

The exact slope magnitudes on the wide box range between two positive values after changing the time and state coordinates. For a chosen positive target k, the error at a point is the absolute difference from k divided by k. Allowing k to vary makes the best common target the arithmetic midpoint of the extreme magnitudes. This differs from the target that centers their logarithms.

**One fixed chart.** Write lo and hi for its extreme rates. At k = (hi+lo)/2 both endpoints have relative error (hi-lo)/(hi+lo), and every rate in between lies within that tolerance. Conversely any k fitting both extreme rates has error at least this large. The theorem `attained_extremes` applies these facts to any log residual that reaches both ends of its symmetric band. No corner assumption is needed for that statement.

**All competing charts.** For log field H and fitted axis terms r(x), s(y), the normalized physical magnitude is exp(H-r-s). Its four corners equal the original corner magnitudes multiplied by positive row and column factors exp(-r) and exp(-s). Their diagonal to off-diagonal product ratio is exp(full), where full is the alternating corner sum of H. When a chart fits a uniform log band of radius L = full/4, the positive rates lie between exp(-L) and exp(L). Their arithmetic midpoint attains the four-corner relative lower bound on the entire rectangle. `optimum` compares this chart against all row and column terms and all positive targets, including competitors with tolerances of one or more.

**M4.** `wide` applies the theorem to the explicit baseline clock and its log-rate perturbation for amplitudes from -1 through 1, on times 1 through 3/2 and states 1/2 through 13/10. The four original corner magnitudes in grid order are 7/4, 31/100, 11/4 and 131/100. Their product ratio is 917/341. Writing u = sqrt(917/341), the smallest worst-case relative error is (u-1)/(u+1), approximately 24.23848307 percent. This number measures slope variation over the rectangle. It does not estimate the integration error at the final time.

Theorems `physical_rate` and `common_scale` identify the rate with the original nonzero field magnitude times the positive axis factors, and show that scaling every rate and its target by the same positive constant preserves the bound. The formal statements use normalized rates and the target in the corresponding units. The positive M4 flux gives rate magnitudes directly. The comparison permits arbitrary additive log-axis terms and thus covers all admissible positive axis derivative factors. The clock's finite-precision inversion and endpoint computations remain separate.

## Replay

Use Python 3.10 or newer and Git. From this folder run [verify.py](verify.py)
with the package index described in the [Balanced guide](../Balanced/README.md).
Replace the paths with local files.

```
python -I -B verify.py "path/to/packages.json" --lean "path/to/lean"
```

The checker uses Lean 4.28.0 and Mathlib at
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. It checks source hashes for
[Balanced](../Balanced/Balanced.lean), [Nonunique](../Nonunique/Nonunique.lean),
[PositiveSlack](../PositiveSlack/PositiveSlack.lean),
[CertifiedClock](../Certified/CertifiedClock.lean),
[BaselineDerivative](../Baseline/BaselineDerivative.lean) and
[Rectangle](../Rectangle/Rectangle.lean). It builds those dependencies
in that order, then [RelativeDistortion](RelativeDistortion.lean), all
in a clean temporary folder.

It checks the eleven named axiom reports in this module and requires
a false claim to fail. For extreme magnitudes 1 and 4 the arithmetic
mean 5/2 yields relative error 3/5. The geometric mean 2 gives relative
error 1 at the upper extreme. Look for `REJECTED_GEOMETRIC_CENTER`
and `RELATIVE_DISTORTION_OK`.
