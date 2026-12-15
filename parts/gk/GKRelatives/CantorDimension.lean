import GrossmanKatz
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Critical Hausdorff measure of the middle-thirds Cantor set

The upper estimate uses finite covers indexed by words in two symbols.
For the lower estimate a surjection onto the unit interval with the usual
staircase modulus suffices. The map and these two properties are explicit
arguments, so this proof can be used with any construction of the staircase.

With the two exact scaling equations and monotonicity, the final section
sharpens the Hölder constant to one. In mathlib's diameter convention the
critical Hausdorff measure of the Cantor set is then exactly one.
-/

noncomputable section
open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter
namespace GK.Fractal

/-- The exponent at which the cost of a two-branch triadic cover stays constant. -/
def triadicExponent : ℝ≥0 :=
  ⟨Real.log 2 / Real.log 3, (div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (Real.log_pos (by norm_num : (1:ℝ) < 3))).le⟩

theorem triadicExponent_pos : 0 < triadicExponent :=
  div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) (Real.log_pos (by norm_num : (1:ℝ) < 3))

@[simp] theorem triadicExponent_coe :
    (triadicExponent : ℝ) = Real.log 2 / Real.log 3 := rfl

theorem triadicExponent_lt_one : triadicExponent < 1 := by
  change Real.log 2 / Real.log 3 < 1
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem triadicExp3 : (3 : ℝ)^(triadicExponent : ℝ) = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3), triadicExponent_coe,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne',
    Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-- Raising the cylinder diameter to the critical exponent gives its dyadic weight. -/
theorem triadicCost (n : ℕ) :
    ((1/3 : ℝ)^n)^(triadicExponent : ℝ) = (1/2 : ℝ)^n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/3), one_div, Real.inv_rpow (by norm_num), triadicExp3,
    one_div]

/-- The left endpoint specified by a word of length `n`. -/
def triadicLeft : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w => ((if w 0 then 2 else 0) + triadicLeft n (Fin.tail w)) / 3

def triadicCover (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Icc (triadicLeft n w) (triadicLeft n w + (1/3 : ℝ)^n)

theorem triadicCover_pre (n : ℕ) : preCantorSet n ⊆ ⋃ w, triadicCover n w := by
  induction n with
  | zero =>
    intro x hx
    exact mem_iUnion.mpr ⟨fun _ => false, by simpa [triadicCover,triadicLeft] using hx⟩
  | succ n ih =>
    intro x hx
    rw [preCantorSet_succ] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · obtain ⟨w,hw⟩ := mem_iUnion.mp (ih hy)
      refine mem_iUnion.mpr ⟨Fin.cons false w, ?_⟩
      simp only [triadicCover, mem_Icc, triadicLeft, Fin.cons_zero, Fin.tail_cons,
        Bool.false_eq_true, if_false, pow_succ] at hw ⊢
      constructor <;> linarith [hw.1, hw.2]
    · obtain ⟨w,hw⟩ := mem_iUnion.mp (ih hy)
      refine mem_iUnion.mpr ⟨Fin.cons true w, ?_⟩
      simp only [triadicCover, mem_Icc, triadicLeft, Fin.cons_zero, Fin.tail_cons,
        if_true, pow_succ] at hw ⊢
      constructor <;> linarith [hw.1, hw.2]

theorem triadicCover_all (n : ℕ) : cantorSet ⊆ ⋃ w, triadicCover n w :=
  (iInter_subset preCantorSet n).trans (triadicCover_pre n)

theorem triadicCover_diam (n : ℕ) (w : Fin n → Bool) :
    EMetric.diam (triadicCover n w) = ENNReal.ofReal ((1/3 : ℝ)^n) := by
  change Metric.ediam (triadicCover n w) = _
  simp [triadicCover, Real.ediam_Icc]

theorem triadicCover_cost (n : ℕ) :
    (∑ w, EMetric.diam (triadicCover n w) ^ (triadicExponent : ℝ)) = 1 := by
  simp only [triadicCover_diam, ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (1/3 : ℝ)^n)
    triadicExponent.coe_nonneg, triadicCost, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    using congrArg ENNReal.ofReal he

/-- Each stage costs one at the critical exponent and the mesh tends to zero. -/
theorem triadicMeasure_le : μH[triadicExponent] cantorSet ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/3 : ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/3 : ℝ)) (by norm_num))
  have h := hausdorffMeasure_le_liminf_sum (ι := fun n => Fin n → Bool)
    triadicExponent cantorSet _ ht triadicCover
    (Eventually.of_forall fun n w => (triadicCover_diam n w).le)
    (Eventually.of_forall triadicCover_all)
  have hc : ∀ n, (∑ w, Metric.ediam (triadicCover n w) ^ (triadicExponent : ℝ)) = 1 :=
    triadicCover_cost
  simpa only [hc, liminf_const] using h

theorem triadicMeasure_lt_top : μH[triadicExponent] cantorSet < ∞ :=
  triadicMeasure_le.trans_lt ENNReal.one_lt_top

section DiscreteEstimate

variable (s : ℝ → ℝ)
  (hsur : s '' cantorSet = Icc (0 : ℝ) 1)
  (hmod : ∀ (n : ℕ) (x : ℝ), x ∈ cantorSet → ∀ (y : ℝ), y ∈ cantorSet →
    |x - y| < (1/3 : ℝ)^n → |s x - s y| ≤ (1/2 : ℝ)^n)
include hsur hmod

/-- Pass from the discrete scale estimate to a Hölder inequality at every distance. -/
theorem triadicDist (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ) (hy : y ∈ cantorSet) :
    |s x - s y| ≤ 2 * |x - y|^(triadicExponent : ℝ) := by
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero]
    positivity
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hex : ∃ n : ℕ, (1/3 : ℝ)^n ≤ |x - y| := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/3:ℝ) < 1)
    exact ⟨n, hn.le⟩
  have hn := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, pow_zero] at hn
    have hs : ∀ z ∈ cantorSet, s z ∈ Icc (0 : ℝ) 1 := by
      rw [← hsur]
      exact fun z hz => mem_image_of_mem s hz
    have hxy : |s x - s y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hs x hx).1, (hs x hx).2, (hs y hy).1, (hs y hy).2]
    linarith [Real.one_le_rpow hn triadicExponent.coe_nonneg]
  | succ n =>
    have hl := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by rw [he]; exact n.lt_succ_self))
    rw [he] at hn
    have h := Real.rpow_le_rpow (by positivity) hn triadicExponent.coe_nonneg
    rw [triadicCost, pow_succ] at h
    linarith [hmod n x hx y hy hl]

theorem triadicHolder : HolderOnWith 2 triadicExponent s cantorSet := by
  intro x hx y hy
  have h := ENNReal.ofReal_le_ofReal (triadicDist s hsur hmod x hx y hy)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) triadicExponent.coe_nonneg]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h

/-- The image has ordinary length one, which forces positive critical measure. -/
theorem triadicMeasure_lower : 1 ≤ 2 * μH[triadicExponent] cantorSet := by
  have h := (triadicHolder s hsur hmod).hausdorffMeasure_image_le triadicExponent_pos
    (by norm_num : (0:ℝ) ≤ 1)
  rw [hsur, hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.rpow_one, mul_one, ENNReal.coe_ofNat] at h
  exact h

theorem triadicMeasure_pos : 0 < μH[triadicExponent] cantorSet := by
  refine pos_iff_ne_zero.mpr fun he => ?_
  have h := triadicMeasure_lower s hsur hmod
  rw [he, mul_zero] at h
  exact (not_le_of_gt zero_lt_one) h

/-- The critical exponent is the Hausdorff dimension of the Cantor set. -/
theorem triadicDim : dimH cantorSet = (triadicExponent : ℝ≥0∞) :=
  dimH_of_hausdorffMeasure_ne_zero_ne_top (triadicMeasure_pos s hsur hmod).ne'
    triadicMeasure_lt_top.ne

/-- The dimension formula with the logarithms displayed. -/
theorem triadicDim_log : dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [triadicDim s hsur hmod, ← triadicExponent_coe, ENNReal.ofReal_coe_nnreal]

end DiscreteEstimate

section Sharp

/-- Across the middle-third gap, the gain in the power of distance covers
the jump in the binary address. -/
private theorem triadicGap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + u^(triadicExponent : ℝ) ≤ (2+u)^(triadicExponent : ℝ) := by
  let p := (triadicExponent : ℝ)
  have hp : 0 ≤ p := triadicExponent.coe_nonneg
  have hp' : p ≤ 1 := triadicExponent_lt_one.le
  let f := fun t : ℝ => (2+t)^p - t^p
  have han : AntitoneOn f (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => 1*p*(2+t)^(p-1) - 1*p*t^(p-1)) ?_ ?_ ?_
    · exact (((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr hp)).sub
        (continuous_id'.rpow_const (fun _ => Or.inr hp))).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact ((((hasDerivAt_id' x).const_add 2).rpow_const
        (Or.inl (by dsimp; linarith [hx.1]))).sub
        ((hasDerivAt_id' x).rpow_const (Or.inl hx.1.ne'))).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx.1 (by linarith) (sub_nonpos.mpr hp')) (by positivity))
  have hh := han hu (right_mem_Icc.mpr zero_le_one) hu.2
  dsimp only [f,p] at hh
  rw [show (2 : ℝ) + 1 = 3 by norm_num, triadicExp3, Real.one_rpow] at hh
  linarith

private theorem triadicRescale {u : ℝ} (hu : 0 ≤ u) :
    (u/3)^(triadicExponent : ℝ) = u^(triadicExponent : ℝ) / 2 := by
  rw [Real.div_rpow hu (by norm_num), triadicExp3]

variable (f : ℝ → ℝ) (hs : f '' cantorSet = Icc (0 : ℝ) 1)
  (hm : Monotone f)
  (split : ∀ {x : ℝ}, x ∈ cantorSet →
    (∃ t ∈ cantorSet, x = t/3) ∨ (∃ t ∈ cantorSet, x = (2+t)/3))
  (left : ∀ {x : ℝ}, x ≤ 1 → f (x/3) = f x / 2)
  (right : ∀ {x : ℝ}, 0 ≤ x → f ((2+x)/3) = (1+f x)/2)
include hs hm split left right

/-- The scaling identities halve the error in the Hölder bound at each step. -/
private theorem triadicError (n : ℕ) (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ)
    (hy : y ∈ cantorSet) (hxy : x ≤ y) :
    f y - f x ≤ (y-x)^(triadicExponent : ℝ) + (1/2 : ℝ)^n := by
  induction n generalizing x y with
  | zero =>
    have hf : ∀ z ∈ cantorSet, f z ∈ Icc (0:ℝ) 1 := by
      rw [← hs]
      exact fun z hz => mem_image_of_mem f hz
    rw [pow_zero]
    linarith [(hf x hx).1, (hf y hy).2, Real.rpow_nonneg (sub_nonneg.mpr hxy) (triadicExponent : ℝ)]
  | succ n ih =>
    rw [pow_succ]
    rcases split hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;>
      rcases split hy with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ <;>
      obtain ⟨ha0,ha1⟩ := cantorSet_subset_unitInterval ha <;>
      obtain ⟨hb0,hb1⟩ := cantorSet_subset_unitInterval hb
    · have hab : a ≤ b := by linarith
      rw [left hb1, left ha1, show b/3 - a/3 = (b-a)/3 by ring, triadicRescale (sub_nonneg.mpr hab)]
      linarith [ih a ha b hb hab]
    · have ht : 1 ≤ 2 + (b-a) := by linarith
      rw [right hb0, left ha1, show (2+b)/3 - a/3 = (2 + (b-a))/3 by ring,
        triadicRescale (by linarith : 0 ≤ 2 + (b-a))]
      rcases le_total a b with hab | hba
      · linarith [ih a ha b hb hab, triadicGap (show b-a ∈ Icc (0:ℝ) 1 from
          ⟨sub_nonneg.mpr hab, by linarith⟩)]
      · linarith [hm hba, Real.one_le_rpow ht triadicExponent.coe_nonneg,
          (by positivity : 0 ≤ (1/2 : ℝ)^n)]
    · linarith
    · have hab : a ≤ b := by linarith
      rw [right hb0, right ha0, show (2+b)/3 - (2+a)/3 = (b-a)/3 by ring,
        triadicRescale (sub_nonneg.mpr hab)]
      linarith [ih a ha b hb hab]

/-- The two exact scaling equations give Hölder constant one. -/
theorem triadicSharpHolder : HolderOnWith 1 triadicExponent f cantorSet := by
  have hd : ∀ x ∈ cantorSet, ∀ y ∈ cantorSet, x ≤ y →
      |f x - f y| ≤ |x - y|^(triadicExponent : ℝ) := by
    intro x hx y hy hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    let z := (y-x)^(triadicExponent : ℝ)
    have ht : Tendsto (fun n : ℕ => z + (1/2 : ℝ)^n) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z) (f := (atTop : Filter ℕ))).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    exact ge_of_tendsto' ht (fun n => triadicError f hs hm split left right n x hx y hy hxy)
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) triadicExponent.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total x y with h | h
  · exact hd x hx y hy h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact hd y hy x hx h

/-- Exact critical measure with mathlib's diameter convention. -/
theorem triadicMeasure_one : μH[triadicExponent] cantorSet = 1 := by
  have h := (triadicSharpHolder f hs hm split left right).hausdorffMeasure_image_le
    triadicExponent_pos (by norm_num : (0:ℝ) ≤ 1)
  rw [hs, hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.rpow_one, mul_one, ENNReal.coe_one, one_mul] at h
  exact le_antisymm triadicMeasure_le h
end Sharp

end GK.Fractal
