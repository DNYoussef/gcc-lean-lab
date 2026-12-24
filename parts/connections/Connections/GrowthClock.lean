import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Log odds for a state strictly between zero and one, with three physical clocks. -/

namespace Connections.Growth
open Real Set

noncomputable def odds (y : Real) := log (y / (1-y))
noncomputable def back (z : Real) := exp z / (1 + exp z)

/-- Log odds can be decoded exactly on the physical domain. -/
theorem inverse {p : Real} (hp : 0 < p) (hq : p < 1) : back (odds p) = p := by
  have h := sub_pos.mpr hq
  unfold back odds
  rw [exp_log (div_pos hp h), div_eq_iff (by positivity)]
  field_simp
  ring

/-- Every real transformed state decodes strictly inside the physical interval. -/
theorem interior (z : Real) : 0 < back z /\ back z < 1 := by
  unfold back
  exact And.intro (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

/-- The log odds derivative is rate times clock speed. -/
theorem matched {y : Real -> Real} {t r v : Real}
    (hp : 0 < y t) (hq : y t < 1)
    (hy : HasDerivAt y (r*v*y t*(1-y t)) t) :
    HasDerivAt (fun x => odds (y x)) (r*v) t := by
  have h := sub_pos.mpr hq
  have g := (hy.div (hy.const_sub 1) h.ne').log (div_pos hp h).ne'
  convert g using 1
  simp only [Pi.div_apply]
  field_simp
  ring

inductive Clock where
  | A | B | C

noncomputable def time (c : Clock) (t : Real) : Real :=
  match c with
  | .A => t
  | .B => t^2/2
  | .C => log t

noncomputable def speed (c : Clock) (t : Real) : Real :=
  match c with
  | .A => 1
  | .B => t
  | .C => 1/t

/-- The three clocks have speeds one, physical time and reciprocal physical time. -/
theorem clock (c : Clock) {t : Real} (ht : 0 < t) :
    HasDerivAt (time c) (speed c t) t := by
  cases c with
  | A => exact hasDerivAt_id' t
  | B =>
    change HasDerivAt (fun x : Real => x^2/2) t t
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
  | C => simpa [speed,time] using hasDerivAt_log ht.ne'

/-- For any qualifying solution, apply the mean value theorem to its conserved difference. -/
theorem endpoint (c : Clock) {T r : Real} (hT : 1 < T) (y : Real -> Real)
    (valid : forall x, x >= 1 /\ x <= T -> 0 < y x /\ y x < 1)
    (ode : forall x, x >= 1 /\ x <= T ->
      HasDerivAt y (r * speed c x * y x * (1-y x)) x) :
    y T = back (odds (y 1) + r * (time c T - time c 1)) := by
  let f := fun x => odds (y x) - r * time c x
  have zero : forall x, x >= 1 /\ x <= T -> HasDerivAt f 0 x := by
    intro x hx
    have g := matched (valid x hx).1 (valid x hx).2 (ode x hx)
    have h := g.sub ((clock c (lt_of_lt_of_le zero_lt_one hx.1)).const_mul r)
    rw [sub_self] at h
    exact h
  have m := exists_hasDerivAt_eq_slope f (fun _ => 0) hT
    (fun t ht => (zero t ht).continuousAt.continuousWithinAt)
    (fun t ht => zero t (Ioo_subset_Icc_self ht))
  have he := m.choose_spec.2
  have eq := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hT.ne')
  have h := valid T (right_mem_Icc.mpr hT.le)
  have key : odds (y 1) + r * (time c T - time c 1) = odds (y T) := by
    dsimp [f] at eq
    linarith
  rw [key, inverse h.1 h.2]

/-- Totalized real operations would decode zero incorrectly at the excluded boundary. -/
theorem boundary : back (odds 0) = 1/2 := by
  norm_num [back, odds]

end Connections.Growth
