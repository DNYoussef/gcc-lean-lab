import GKRelatives.AD
import GKRelatives.QuasiArithmetic
import GKRelatives.Maslov
import GKRelatives.Tsallis
import GKRelatives.Nonstandard
import GKRelatives.Dimension
import GKRelatives.Fractional
import GKRelatives.Operational
import GKRelatives.Umbral
import GKRelatives.Grids
import GKRelatives.Bashirov

/-!
# Results using several calculi in a single proof

A reverse gradient certifies Buckingham factorization. A forward tangent
agrees with infinitesimal slopes and limits of q-differences. A pair of
half integrals realizes operational integration and scalar product integration.
The umbral conversion sends the polynomial derivative to the Hilger difference.
-/
noncomputable section
open Filter Topology Polynomial

namespace GK.Connections
open GK.Dimension

section Units
variable {m n : ℕ} (M : Dimensions m n) (e : AD.Expr (Fin n))

/-- The expression reads the logarithms of positive measurements. -/
def law (x : Quantities n) : ℝ := e.eval (logVec x)

/-- An exact criterion for a constant change in log-output along every unit direction.
The global validity hypothesis is essential when the expression contains partial primitives. -/
theorem unit_response_iff (hv : ∀ x, e.Valid x) (w : Dimension.Vector m →ₗ[ℝ] ℝ) :
    (∀ u x, law e (rescale M u x) = law e x + w u) ↔
    (∀ u x, ∑ i, e.gradient x i * M u i = w u) := by
  simp only [AD.Expr.gradient, AD.Expr.adjoint, one_mul]
  constructor
  · intro h u x
    have he : (fun t : ℝ => e.eval (fun i => x i + t * M u i)) =
        fun t => e.eval x + t * w u := by
      funext t
      simpa only [law, log_rescale, log_expVec, map_smul, smul_eq_mul]
        using h (t • u) (expVec x)
    have hd := e.hasDerivAt_line x (M u) (hv x)
    rw [he] at hd
    exact hd.unique (by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (w u)).const_add (e.eval x)))
  · intro h u x
    let γ : ℝ → Dimension.Vector n := fun t i => logVec x i + t * M u i
    let F := fun t => e.eval (γ t) - t * w u
    have hd (t : ℝ) : HasDerivAt F 0 t := by
      have hp (i : Fin n) : HasDerivAt (fun s => γ s i) (M u i) t := by
        simpa only [γ,one_mul] using (((hasDerivAt_id' t).mul_const (M u i)).const_add (logVec x i))
      simpa only [F, h, one_mul, sub_self] using
        (e.hasDerivAt_path (γ := γ) (hv (γ t)) hp).sub ((hasDerivAt_id' t).mul_const (w u))
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) 1 0
    have ha : γ 1 = logVec x + M u := by funext i; simp [γ]
    have hb : γ 0 = logVec x := by funext i; simp [γ]
    simp only [F, ha, hb, one_mul, zero_mul, sub_zero] at hc
    rw [law, log_rescale, law, sub_eq_iff_eq_add.mp hc]

/-- The gradient is orthogonal to the unit directions everywhere iff the law has
a unique expression in the n-rank independent Π groups. -/
theorem gradient_pi (hv : ∀ x, e.Valid x) :
    (∀ u x, ∑ i, e.gradient x i * M u i = 0) ↔
    ∃! g : Quantities (count M) → ℝ, ∀ x, law e x = g (groups M x) := by
  rw [← buckingham]
  simpa only [Invariant, LinearMap.zero_apply, add_zero] using (unit_response_iff M e hv 0).symm

theorem positive_response_iff (hv : ∀ x, e.Valid x) (w : Dimension.Vector m →ₗ[ℝ] ℝ) :
    (∀ u x, Real.exp (law e (rescale M u x)) = Real.exp (law e x) * Real.exp (w u)) ↔
    (∀ u x, ∑ i, e.gradient x i * M u i = w u) := by
  simpa only [← Real.exp_add, Real.exp_eq_exp] using unit_response_iff M e hv w

end Units

section Slopes
variable {A B : Type*} (α : Scale A) (β : Scale B)
variable (e : AD.Expr Unit) (x : A)

theorem forward_hyperreal (h : e.Valid (fun _ => α.symm x)) :
    Nonstandard.HasSlope α β (e.generated α β) (e.forward α β x).2 x :=
  Nonstandard.hasD_iff.mp (e.forward_hasD α β x h)

theorem forward_jackson (h : e.Valid (fun _ => α.symm x)) (hx : α.symm x ≠ 0) :
    Tendsto (fun q => Jackson.D q (coord α β (e.generated α β)) (α.symm x))
      (𝓝[≠] 1) (𝓝 (β.symm (e.forward α β x).2)) :=
  Jackson.tendsto_derivative hx (e.forward_hasD α β x h)

theorem forward_multiplicative (t : ℝ) (ht : e.Valid (fun _ => t)) :
    Bashirov.HasStarDerivAt (e.generated classical geometric)
      (e.forward classical geometric t).2 t :=
  Bashirov.hasStarDerivAt_iff_gk.mpr (e.forward_hasD classical geometric t ht)
end Slopes

section Integrals
open Operational

theorem half_operational {A B : Type*} (α : Scale A) (β : Scale B)
    (p : ℝ[X]) (x : A) (hx : 0 ≤ α.symm x) :
    Fractional.onScale α β (α 0) (1/2)
      (Fractional.onScale α β (α 0) (1/2) (generated α β p)) x =
        generated α β (X * p) x := by
  have hr : α.symm (α 0) ≤ α.symm x := by simpa
  have hf : IntegrableOnScale α β (generated α β p) (α 0) x := by
    rw [IntegrableOnScale, generated, coord_lift]
    exact (continuous_signal p).intervalIntegrable _ _
  rw [Fractional.onScale_half_twice hr hf, GK.integral, generated, coord_lift,
    Equiv.symm_apply_apply, primitive, generated, lift]

theorem half_volterra {a b : ℝ} (hab : a ≤ b) (f : ℝ → Pos)
    (hf : ContOn classical geometric f a b) :
    (Fractional.onScale classical geometric a (1/2)
      (Fractional.onScale classical geometric a (1/2) f) b).val =
      Volterra.productIntegral (fun t => Real.log (f t).val) a b := by
  have hi : IntegrableOnScale classical geometric f a b :=
    ContinuousOn.intervalIntegrable hf
  rw [Fractional.onScale_half_twice (show classical.symm a ≤ classical.symm b from hab) hi]
  exact Bashirov.starIntegral_eq_volterra hab hf

end Integrals

/-- On the unit grid, Rota's transfer changes ordinary differentiation into
the Hilger derivative of the polynomial in the falling-factorial basis. -/
theorem umbral_hilger (p : ℝ[X]) (n : ℕ) :
    Hilger.HasDelta (Hilger.uniformGrid one_pos)
      (fun t => (Umbral.toFalling p).eval t) ((Umbral.toFalling p.derivative).eval n) n := by
  rw [← Umbral.forward_toFalling, Umbral.forward_eval]
  simpa using Hilger.uniform_delta one_pos (fun t => (Umbral.toFalling p).eval t) n

section Means
open QuasiArithmetic Maslov Finset

/-- Normalize the Maslov partition sum by the number of observations. -/
def thermalMean (h : ℝ) : Family ℝ where
  eval x := h * Real.log (avg (fun i => Real.exp (x i / h)))

theorem thermal_generator {h : ℝ} (hh : 0 < h) :
    Generates (thermalMean h) (fun t => Real.exp (t/h)) := by
  intro ι fi ne x
  change Real.exp (h * Real.log _ / h) = _
  rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_log]
  · rfl
  · exact div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (Nat.cast_pos.mpr Fintype.card_pos)

theorem thermal_kn {h : ℝ} (hh : 0 < h) : KN (thermalMean h) :=
  Generates.kn (thermal_generator hh) (by fun_prop)
    (fun _ _ hlt => Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hlt hh))

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem thermal_eq {h : ℝ} (x : ι → ℝ) :
    (thermalMean h).eval x = smoothMax h univ x - h * Real.log (Fintype.card ι) := by
  have hn := (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card ι)
  have hp : 0 < ∑ i, Real.exp (x i / h) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  simp only [thermalMean, avg, smoothMax, Real.log_div hp.ne' hn.ne', mul_sub]

theorem thermal_limit (x : ι → ℝ) :
    Tendsto (fun h => (thermalMean h).eval x) (𝓝[>] 0) (𝓝 (univ.sup' univ_nonempty x)) := by
  have hz : Tendsto (fun h : ℝ => h * Real.log (Fintype.card ι)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
      (Real.log (Fintype.card ι))
  simp_rw [thermal_eq]
  simpa using (finite_limit univ_nonempty x).sub hz

/-- A pointwise limit of KN means can fail the strict increase axiom. -/
theorem max_fails_strict : ¬StrictMono (fun x : Fin 2 → ℝ => max (x 0) (x 1)) := by
  intro h
  have hlt : (fun i : Fin 2 => if i = 0 then (0:ℝ) else 2) <
      (fun i : Fin 2 => if i = 0 then (1:ℝ) else 2) := by
    exact Pi.lt_def.mpr ⟨fun i => by dsimp only; split <;> norm_num, 0, by norm_num⟩
  have hh := h hlt
  norm_num at hh

/-- q-sum coordinates induce a classical quasi-arithmetic mean on their own realm. -/
theorem tsallis_kn (q : ℝ) : KN (ofScale (Tsallis.chart q)) := by
  let S : Set ℝ := {x : ℝ | 0 < 1+(1-q)*x}
  haveI : Set.OrdConnected S := by
    refine ⟨fun {x} hx {y} hy z hz => ?_⟩
    change 0 < 1+(1-q)*z
    rcases le_total 0 (1-q) with h | h
    · exact lt_of_lt_of_le hx (add_le_add_right (mul_le_mul_of_nonneg_left hz.1 h) _)
    · exact lt_of_lt_of_le hy (add_le_add_right (mul_le_mul_of_nonpos_left hz.2 h) _)
  letI : OrderTopology (Tsallis.Realm q) := inferInstanceAs (OrderTopology S)
  apply ofScale_kn
  · change Continuous (fun x : Tsallis.Realm q => Tsallis.decode q x.val)
    unfold Tsallis.decode
    by_cases h : q = 1
    · simp only [if_pos h]
      exact continuous_subtype_val
    simp only [if_neg h]
    exact (Continuous.log (by fun_prop) (fun x => x.property.ne')).div_const _
  · have henc : StrictMono (Tsallis.encode q) := strictMono_of_deriv_pos fun x => by
      rw [(Tsallis.hasDerivAt_encode q x).deriv, Tsallis.base_encode]
      exact Real.exp_pos _
    have hmono : StrictMono (Tsallis.chart q) := fun _ _ h => henc h
    intro x y h
    rw [← hmono.lt_iff_lt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h

/-- The all-arity family obtained in the zero-temperature limit. -/
def maxFamily : Family ℝ where
  eval x := Finset.univ.sup' univ_nonempty x

/-- The limit itself has no continuous strictly increasing KN representation. -/
theorem max_not_generated :
    ¬ ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ Generates maxFamily g := by
  intro h
  have ht := (kolmogorov_nagumo.mpr h).strict (Fin 2)
  have he : maxFamily.eval (ι := Fin 2) = fun x => max (x 0) (x 1) := by
    funext x
    apply le_antisymm
    · apply (Finset.sup'_le_iff univ_nonempty x).mpr
      intro i _
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' x (mem_univ _)) (Finset.le_sup' x (mem_univ _))
  exact max_fails_strict (he ▸ ht)

end Means
end GK.Connections
