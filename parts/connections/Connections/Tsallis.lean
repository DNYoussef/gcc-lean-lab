import GKRelatives.Tsallis
import Connections.Generated

/-!
# The Tsallis charts are exact charts

Two links between the Tsallis part of the GK library and the exact-chart theorem.

* The Tsallis decoder is the exact chart of the linear field `1 + (1 - q) x` on its
  realm, for every `q` (at `q = 1` the field is `1` and the decoder is the identity).
  So the GK scale `Tsallis.chart q` is the constant-speed chart of that field, and
  every global solution is uniform in that scale.
* The q-logarithm is the power chart (Box-Cox, exponent `1 - q`) shifted by a
  constant, so it is an exact chart for `y' = y ^ q`. Box-Cox with exponent `lambda`,
  the q-logarithm with `q = 1 - lambda`, and the exact chart of `y ^ (1 - lambda)` are
  one choice, not three.
-/

noncomputable section

namespace Connections

/-- The Tsallis decoder is an exact chart for `x' = 1 + (1 - q) x` on its realm. -/
theorem isExactChart_tsallis_decode (q : Real) :
    IsExactChart (fun x => 1 + (1 - q) * x) (GK.Tsallis.decode q)
      (fun x => 0 < 1 + (1 - q) * x) where
  ne_zero x hx := hx.ne'
  hasDerivAt x hx := by
    by_cases hq : q = 1
    . subst hq
      have e : GK.Tsallis.decode 1 = fun x => x := by
        funext x
        simp [GK.Tsallis.decode]
      rw [e]
      simpa using hasDerivAt_id' x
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
the Tsallis scale: `x t = encode q (t + c)`. -/
theorem tsallis_linear_flow (q : Real) {y : Real -> GK.Tsallis.Realm q}
    (hy : forall t, HasDerivAt (fun s => (y s).val) (1 + (1 - q) * (y t).val) t) :
    exists c : Real, y = GK.uniform GK.classical (GK.Tsallis.chart q) 1 c :=
  eq_uniform_of_isExactChart (isExactChart_tsallis_decode q) (GK.Tsallis.chart q)
    Subtype.val (fun _ => rfl) (fun t => (y t).property) hy

/-- The q-logarithm is the power chart for `y' = y ^ q` plus a constant. -/
theorem qlog_eq_power_chart {q : Real} (hq : Ne q 1) (x : GK.Pos) :
    (GK.Tsallis.qlog q x).val = x.val ^ (1 - q) / (1 * (1 - q)) + -1 / (1 - q) := by
  rw [GK.Tsallis.val_log hq]
  ring

/-- Along a solution of `y' = y ^ q` (`q` not one), the q-logarithm advances by
exactly the elapsed time. -/
theorem qlog_flow {q : Real} (hq : Ne q 1) {y : Real -> GK.Pos} {s t : Real} (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> HasDerivAt (fun u => (y u).val) ((y r).val ^ q) r) :
    (GK.Tsallis.qlog q (y t)).val - (GK.Tsallis.qlog q (y s)).val = t - s := by
  have k := (isExactChart_power 1 q one_ne_zero hq).sub_eq (y := fun u => (y u).val) hst
    (fun r h1 h2 => And.intro (y r).property (by simpa using hy r h1 h2))
  rw [qlog_eq_power_chart hq, qlog_eq_power_chart hq]
  linarith

end Connections
