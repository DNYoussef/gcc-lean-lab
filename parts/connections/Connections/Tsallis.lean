import GKRelatives.Tsallis
import Connections.Generated

/-!
# The Tsallis charts are exact charts

Two links between the Tsallis part of the GK library and the exact-chart theorem.

* The Tsallis decoder is the exact chart of the affine field `1 + (1 - q) x` on its
  realm, for every `q` (at `q = 1` the field is `1` and the decoder is the identity).
  So the inverse `decode q` of the GK scale `Tsallis.chart q` is the constant-speed chart of
  that field, and every solution defined for all real time and staying in the realm is
  uniform in that scale.
* On positive values and for `q` different from one, the q-logarithm
  equals the Box-Cox transform with exponent `1 - q`. It gives elapsed
  time along positive solutions of `y' = y ^ q`.
  The Lean power chart for this field equals the q-logarithm plus
  `1 / (1 - q)`. That constant cancels in each increment.

What is proved, in plain words. `GK.Tsallis.decode q x` is `log (1 + (1 - q) x) / (1 - q)`
(and `x` when `q = 1`); it is the inverse of the Tsallis scale `GK.Tsallis.chart q`, whose
realm is the set of `x` with `1 + (1 - q) x > 0`. (1) `decode q` is an exact chart for
`x' = 1 + (1 - q) x` on that realm, for every real `q`. (2) Every solution defined for all real time that
stays in the
realm is `encode q (t + c)`. (3) For `q` not one, the q-logarithm of `x > 0`
is `x ^ (1 - q) / (1 - q) - 1 / (1 - q)`: the power chart of `y' = y ^ q` plus the constant
`-1 / (1 - q)`.
(4) Take `q` different from one and `s <= t`. For a positive function y with
two-sided derivative `y(r)^q` at every `r` in `[s,t]`, including the endpoints,
the q-logarithm increases by exactly `t - s`.

Idea of the argument. (1) For `q` not one, the chain rule on `log (1 + (1 - q) x)` gives
derivative `(1 - q) / (1 + (1 - q) x)`, and dividing by `1 - q` gives
`1 / (1 + (1 - q) x)`; at `q = 1` the decoder is the identity function. (2) then follows from `Generated`.
(3) is algebra on the
library formula for the q-logarithm. (4) combines (3) with the power chart increment.

The formulas in [BoxCox1964, (1)] and [BorgesDaCosta2021, (1)] agree on
positive inputs when `lambda = 1 - q` is nonzero. Splitting the numerator
gives the shift in (3). It is `GK.Tsallis.qlog q` that gives unit speed for
the power field in (4). The affine field in (1) and (2) uses a different
chart, `GK.Tsallis.decode q`. For example, at q = 0 these functions are
x - 1 and log(1 + x), respectively, on their common positive domain.

References

* [BoxCox1964] G. E. P. Box and D. R. Cox, "An Analysis of Transformations",
  Journal of the Royal Statistical Society, Series B 26 (1964), 211-252.
  Section 3, equation (1), p. 214. https://www.jstor.org/stable/2984418
* [BorgesDaCosta2021] E. P. Borges and B. G. da Costa, "Deformed mathematical
  objects stemming from the q-logarithm function", arXiv:2105.01549v1, 2021.
  Section I, equation (1), p. 2. https://arxiv.org/pdf/2105.01549v1
-/

noncomputable section

namespace Connections

/-- The Tsallis decoder is an exact chart for `x' = 1 + (1 - q) x` on its realm, that is,
where `1 + (1 - q) x > 0`. For `q` not one, the chain rule gives the derivative of
`log (1 + (1 - q) x)` as `(1 - q) / (1 + (1 - q) x)`; dividing by `1 - q` gives
`1 / (1 + (1 - q) x)`. At `q = 1` the decoder is the identity, whose derivative is one. -/
theorem isExactChart_tsallis_decode (q : Real) :
    IsExactChart (fun x => 1 + (1 - q) * x) (GK.Tsallis.decode q)
      (fun x => 0 < 1 + (1 - q) * x) where
  ne_zero x hx := hx.ne'
  hasDerivAt x hx := by
    by_cases hq : q = 1
    -- Case `q = 1`: the decoder is the identity and the field is the constant one.
    . subst hq
      have e : GK.Tsallis.decode 1 = fun x => x := by
        funext x
        simp [GK.Tsallis.decode]
      rw [e]
      simpa using hasDerivAt_id' x
    -- Case `q` not one: unfold the decoder to `log (1 + (1 - q) x) / (1 - q)` and use the
    -- chain rule for `log`; the factor `1 - q` cancels against the division.
    . have hq' : Ne (1 - q) 0 := sub_ne_zero.mpr (Ne.symm hq)
      have e : GK.Tsallis.decode q = fun x => Real.log (1 + (1 - q) * x) / (1 - q) := by
        funext x
        simp [GK.Tsallis.decode, hq]
      rw [e]
      have d := ((((hasDerivAt_id' x).const_mul (1 - q)).const_add 1).log
        hx.ne').div_const (1 - q)
      convert d using 1
      have hx' := hx.ne'
      field_simp

/-- Every global solution of `x' = 1 + (1 - q) x` in the Tsallis realm is uniform in
the Tsallis scale: `x t = encode q (t + c)`. The solution is real-valued with derivative
`1 + (1 - q) x t` at every real time, and the realm membership of `x t` is its domain
condition. This is the previous theorem fed into `eq_uniform_of_isExactChart`. -/
theorem tsallis_linear_flow (q : Real) {y : Real -> GK.Tsallis.Realm q}
    (hy : forall t, HasDerivAt (fun s => (y s).val) (1 + (1 - q) * (y t).val) t) :
    exists c : Real, y = GK.uniform GK.classical (GK.Tsallis.chart q) 1 c :=
  eq_uniform_of_isExactChart (isExactChart_tsallis_decode q) (GK.Tsallis.chart q)
    Subtype.val (fun _ => rfl) (fun t => (y t).property) hy

/-- The q-logarithm is the power chart for `y' = y ^ q` plus a constant, for `q` not one:
`(x ^ (1 - q) - 1) / (1 - q) = x ^ (1 - q) / (1 * (1 - q)) + (-1) / (1 - q)`. The proof
substitutes the library formula and the two sides agree by splitting the fraction (`ring`
checks it). -/
theorem qlog_eq_power_chart {q : Real} (hq : Ne q 1) (x : GK.Pos) :
    (GK.Tsallis.qlog q x).val = x.val ^ (1 - q) / (1 * (1 - q)) + -1 / (1 - q) := by
  rw [GK.Tsallis.val_log hq]
  ring

/-- Along a solution of `y' = y ^ q` (`q` not one), the q-logarithm advances by
exactly the elapsed time: for `q` not one and `s <= t`, if the positive function `y` has derivative
`(y r) ^ q` at each `r` in `[s, t]` then `qlog (y t) - qlog (y s) = t - s`. The power chart
increases by `t - s` (field with `k = 1`), and the constant in (3) cancels in the difference. -/
theorem qlog_flow {q : Real} (hq : Ne q 1) {y : Real -> GK.Pos} {s t : Real} (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> HasDerivAt (fun u => (y u).val) ((y r).val ^ q) r) :
    (GK.Tsallis.qlog q (y t)).val - (GK.Tsallis.qlog q (y s)).val = t - s := by
  -- The power chart (with `k = 1`) increases by exactly `t - s` along the solution.
  have k := (isExactChart_power 1 q one_ne_zero hq).sub_eq (y := fun u => (y u).val) hst
    (fun r h1 h2 => And.intro (y r).property (by simpa using hy r h1 h2))
  -- Rewrite both q-logarithms as power chart plus the same constant; the constants cancel.
  rw [qlog_eq_power_chart hq, qlog_eq_power_chart hq]
  linarith

end Connections
