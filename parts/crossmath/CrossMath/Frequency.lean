import CrossMath.Maslov
import GrossmanKatz.Geometric
import Synergetics.FCCShell

/-!
# Positive frequency, area, volume and actual FCC shell counts

The shell interpolant is a choice. The final secant theorem uses only the
integer counts and so its conclusion is independent of that choice.
-/
noncomputable section
namespace CrossMath.Frequency
open GK Synergetics Filter Topology Real

/-- A full converse, with the exponent fixed in advance. -/
theorem elasticity_iff_power (f : Pos → Pos) (p : ℝ) :
    (∀ a, HasD geometric geometric f (geometric p) a) ↔
    ∃ C : ℝ, 0 < C ∧ ∀ a : Pos, (f a).val = C * a.val ^ p := by
  rw [const_derivative_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨exp c, exp_pos c, bigeometric_uniform p c⟩
  · rintro ⟨c, hc, hf⟩
    refine ⟨log c, ?_⟩
    funext a
    apply Subtype.ext
    rw [bigeometric_uniform, exp_log hc, hf]

theorem power_rescaled {f : Pos → Pos} {p C : ℝ} (hc : 0 < C)
    (hf : ∀ a : Pos, (f a).val = C * a.val ^ p) (u v a : Pos) :
    HasD geometric geometric (shift geometric geometric u v f)
      (geometric p) (GK.add geometric a u) := by
  rw [bigeometric_scale_free]
  exact (elasticity_iff_power f p).mpr ⟨C, hc, hf⟩ a

/-- Heron's area formula expressed in squared side lengths in the imported metric. -/
def area (a b c : Point) : ℝ :=
  √(4 * edgeSq a b * edgeSq a c - (edgeSq a b + edgeSq a c - edgeSq b c)^2) / 4

theorem scale_edgeSq (a b : Point) (r : ℝ) :
    edgeSq (r • a) (r • b) = r^2 * edgeSq a b := by
  simp only [edgeSq, Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_area (a b c : Point) (r : ℝ) :
    area (r • a) (r • b) (r • c) = r^2 * area a b c := by
  unfold area
  rw [scale_edgeSq, scale_edgeSq, scale_edgeSq]
  set x := edgeSq a b
  set y := edgeSq a c
  set z' := edgeSq b c
  rw [show 4 * (r^2*x) * (r^2*y) - (r^2*x + r^2*y - r^2*z')^2 =
      (r^2)^2 * (4*x*y - (x+y-z')^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

theorem reference_area : area v w z = √3 / 4 := by
  obtain ⟨h₁, h₂, _, h₃, _, _⟩ := reference_regular
  norm_num [area, h₁, h₂, h₃]

def surface (a b c : Point) (ha : 0 < area a b c) (x : Pos) : Pos :=
  ⟨area (x.val • a) (x.val • b) (x.val • c), by
    rw [scale_area]
    exact mul_pos (pow_pos x.property _) ha⟩

def solid (a b c d : Point) (hv : 0 < tv a b c d) (x : Pos) : Pos :=
  ⟨tv (x.val • a) (x.val • b) (x.val • c) (x.val • d), by
    rw [scale_tv, abs_of_pos x.property]
    exact mul_pos (pow_pos x.property _) hv⟩

theorem area_hasD (a b c : Point) (ha : 0 < area a b c) :
    ∀ x, HasD geometric geometric (surface a b c ha) (geometric 2) x := by
  apply (elasticity_iff_power _ _).mpr
  refine ⟨_, ha, fun x => ?_⟩
  simp [surface, scale_area, mul_comm]

theorem volume_hasD (a b c d : Point) (hv : 0 < tv a b c d) :
    ∀ x, HasD geometric geometric (solid a b c d hv) (geometric 3) x := by
  apply (elasticity_iff_power _ _).mpr
  refine ⟨_, hv, fun x => ?_⟩
  simp only [solid]
  rw [scale_tv, abs_of_pos x.property, mul_comm]
  exact congrArg (fun t => tv a b c d * t) (by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast x.val 3).symm)

/-- Evaluate the chosen extension on the real line. Only x > 0 is used as log input. -/
def shell (x : ℝ) : Pos := ⟨10*x^2 + 2, by positivity⟩

theorem shell_lattice {n : ℕ} (hn : 0 < n) :
    (shell n).val = ((Synergetics.Lattice.shell n).ncard : ℝ) := by
  rw [Synergetics.Lattice.shell_count hn]
  simp [shell]

theorem center_exception :
    (shell 0).val = 2 ∧ (Synergetics.Lattice.shell 0).ncard = 1 := by
  simp [shell, Synergetics.Lattice.shell_zero]

def elasticity (x : ℝ) : ℝ := 20*x^2 / (10*x^2 + 2)

theorem shell_hasD (a : Pos) :
    HasD geometric geometric (onPos shell) (geometric (elasticity a.val)) a := by
  have hd : HasDerivAt (fun x => (shell x).val) (20*a.val) a.val := by
    convert (((hasDerivAt_id' a.val).pow 2).const_mul 10).add_const 2 using 1
    simp [shell]
    ring
  have h := hasD_bigeometric (f := shell) (a := a) hd
  rwa [show a.val * (20 * a.val) / (shell a.val).val = elasticity a.val by
    simp only [elasticity, shell]; ring] at h

theorem shell_decoded (a : Pos) :
    log (D geometric geometric (onPos shell) a).val = elasticity a.val := by
  rw [(shell_hasD a).D_eq, geometric_apply, log_exp]

theorem deficit (x : ℝ) : 2 - elasticity x = 4 / (10*x^2 + 2) := by
  unfold elasticity
  field_simp <;> ring

theorem elasticity_range {x : ℝ} (hx : 0 < x) :
    0 < elasticity x ∧ elasticity x < 2 := by
  refine ⟨by unfold elasticity; positivity, sub_pos.mp ?_⟩
  rw [deficit]
  positivity

theorem elasticity_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    elasticity x < elasticity y := by
  have h : 4 / (10*y^2 + 2) < (4 : ℝ) / (10*x^2 + 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by nlinarith [sq_lt_sq' (by linarith : -y < x) hxy])
  rw [← deficit, ← deficit] at h
  linarith

theorem shell_not_power :
    ¬ ∃ p C : ℝ, 0 < C ∧ ∀ a : Pos, (onPos shell a).val = C * a.val ^ p := by
  rintro ⟨p, C, hc, hp⟩
  have h := (elasticity_iff_power (onPos shell) p).mpr ⟨C, hc, hp⟩
  have he (x : Pos) := geometric.injective ((shell_hasD x).unique (h x))
  have h1 : elasticity 1 = p := he ⟨1, by norm_num⟩
  have h2 : elasticity 2 = p := he ⟨2, by norm_num⟩
  exact (elasticity_strict (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)).ne
    (h1.trans h2.symm)

theorem elasticity_limit : Tendsto elasticity atTop (𝓝 2) := by
  have h : Tendsto (fun x : ℝ => 10*x^2 + 2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun x : ℝ => 10*x^2) (fun x => by exact le_add_of_nonneg_right (by norm_num)) ?_
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  have t := (tendsto_const_nhds (x := (2:ℝ))).sub (h.const_div_atTop 4)
  rw [sub_zero] at t
  exact t.congr (fun x => by rw [← deficit]; ring)

/-- True, adjacent, integer shells. No derivative of a cardinality is assumed. -/
def count (n : ℕ) : ℝ := (Synergetics.Lattice.shell n).ncard

def secant (n : ℕ) : ℝ :=
  (log (count (n+1)) - log (count n)) / (log (n+1 : ℝ) - log n)

theorem secant_bounds {n : ℕ} (hn : 0 < n) :
    elasticity n < secant n ∧ secant n < 2 := by
  let a : Pos := ⟨n, by exact_mod_cast hn⟩
  let b : Pos := ⟨↑(n+1 : ℕ), by positivity⟩
  have hab : GK.lt geometric a b :=
    log_lt_log a.property (by dsimp [a, b]; norm_num)
  have hc : Continuous (coord geometric geometric (onPos shell)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (shell_hasD (geometric t)).contAt
    simpa only [ContAt, Equiv.symm_apply_apply] using h
  obtain ⟨c, hca, _, h⟩ := GK.mean_value hab hc.continuousOn
    (fun x _ _ => (shell_hasD x).diffAt)
  have hval := congrArg geometric.symm (h.unique (shell_hasD c))
  rw [gradient, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
  change (log (shell ↑(n+1 : ℕ)).val - log (shell n).val) /
    (log ↑(n+1 : ℕ) - log n) = elasticity c.val at hval
  rw [shell_lattice (Nat.succ_pos _), shell_lattice hn, Nat.cast_add, Nat.cast_one] at hval
  have heq : secant n = elasticity c.val := hval
  rw [heq]
  exact ⟨elasticity_strict a.property ((log_lt_log_iff a.property c.property).mp hca),
    (elasticity_range c.property).2⟩

theorem secant_limit : Tendsto secant atTop (𝓝 2) := by
  exact (elasticity_limit.comp tendsto_natCast_atTop_atTop).squeeze' tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hn => (secant_bounds hn).1.le)
    ((eventually_gt_atTop 0).mono fun _ hn => (secant_bounds hn).2.le)

end CrossMath.Frequency
