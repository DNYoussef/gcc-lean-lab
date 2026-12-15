import GKRelatives.CantorMeasure
import GKRelatives.Staircase
import GKRelatives.DeltaIntegral

/-!
# Calculus with respect to the mass of the Cantor set

The exact Hausdorff measure supplies the integration variable. Both ends of
every gap have the same mass coordinate. A derivative only sees nearby values,
so recovering increments by integration requires matching the two endpoint
values. The necessity and sufficiency of this condition are proved below.
-/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GK.Fractal

def clock : Staircase.Clock := ⟨stair, stair_mono, stair_cont⟩

@[simp] theorem clock_val (x : ℝ) : clock x = stair x := rfl

theorem measure_eq : cantorMeasure = clock.measure := by
  apply Measure.ext_of_Iic
  intro x
  have h0 : Tendsto clock.stieltjes atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    exact (stair_le_zero hy).symm
  rw [cumulative, Staircase.Clock.measure, StieltjesFunction.measure_Iic _ h0, sub_zero]
  rfl

theorem carried : ∀ᵐ t ∂clock.measure, t ∈ cantorSet := by
  rw [← measure_eq, cantorMeasure]
  exact ae_restrict_mem isClosed_cantorSet.measurableSet

def massIntegral (f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, f t ∂cantorMeasure

theorem mass_eq (f : ℝ → ℝ) (a b : ℝ) :
    massIntegral f a b = Staircase.integral clock f a b := by
  rw [massIntegral, measure_eq]
  rfl

theorem mass_const (a b c : ℝ) :
    massIntegral (fun _ => c) a b = (stair b - stair a) * c := by
  rw [mass_eq, Staircase.integral_const]
  rfl

theorem mass_change {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    massIntegral (g ∘ stair) a b = ∫ t in stair a..stair b, g t := by
  rw [mass_eq]
  exact Staircase.integral_comp clock g a b hg

/-- The membership proof excludes a vacuous derivative off the set. -/
def HasMassDerivAt (f : ℝ → ℝ) (d x : ℝ) :=
  x ∈ cantorSet ∧ Staircase.HasD clock cantorSet f d x

variable {x a b d e : ℝ} {f g : ℝ → ℝ}

theorem mass_filter (x : ℝ) : Staircase.varying clock cantorSet x = 𝓝[cantorSet \ {x}] x :=
  Staircase.varying_eq (eventually_vary x)

theorem hasMass_iff : HasMassDerivAt f d x ↔ x ∈ cantorSet ∧
    Tendsto (fun y => (f y - f x)/(stair y - stair x)) (𝓝[cantorSet \ {x}] x) (𝓝 d) := by
  rw [HasMassDerivAt, Staircase.HasD, mass_filter]
  rfl

theorem HasMassDerivAt.unique (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt f e x) : d = e :=
  hf.2.unique hg.2 (varying_neBot hf.1)

theorem HasMassDerivAt.continuous (hf : HasMassDerivAt f d x) : ContinuousWithinAt f cantorSet x := by
  have h := hf.2.tendsto
  rw [mass_filter] at h
  exact (continuousWithinAt_diff_singleton (y := x)).mp h

theorem HasMassDerivAt.sub (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt g e x) :
    HasMassDerivAt (fun y => f y - g y) (d-e) x := ⟨hf.1,hf.2.sub hg.2⟩

theorem HasMassDerivAt.mul (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt g e x) :
    HasMassDerivAt (fun y => f y * g y) (d*g x + f x*e) x := ⟨hf.1,hf.2.mul hg.2⟩

theorem mass_chain (hx : x ∈ cantorSet) (hg : HasDerivAt g d (stair x)) :
    HasMassDerivAt (g ∘ stair) d x := ⟨hx, Staircase.hasD_comp clock cantorSet hg⟩

theorem mass_stair (hx : x ∈ cantorSet) : HasMassDerivAt stair 1 x :=
  ⟨hx,Staircase.hasD_self clock cantorSet x⟩

/-- A generated derivative pulls back to a derivative along the mass parameter. -/
theorem mass_generated {A B : Type*} {α : Scale A} {β : Scale B} {F : A → B}
    {v : B} (hx : x ∈ cantorSet) (hf : GK.HasD α β F v (α (stair x))) :
    HasMassDerivAt ((coord α β F) ∘ stair) (β.symm v) x := by
  rw [GK.HasD, Equiv.symm_apply_apply] at hf
  exact mass_chain hx hf

theorem firstFTC (hf : ContinuousOn f cantorSet) (a : ℝ) (hx : x ∈ cantorSet) :
    HasMassDerivAt (massIntegral f a) (f x) x := by
  have he : massIntegral f a = Staircase.integral clock f a := funext (mass_eq f a)
  rw [he]
  exact ⟨hx, Staircase.firstFTC_on clock cantorSet a x isClosed_cantorSet carried hf hx⟩

/-- Both the time-scale and the mass calculus live on the same closed set. -/
def cantorTime : Hilger.TimeScale :=
  ⟨cantorSet, ⟨0,zero_mem_cantorSet⟩, isClosed_cantorSet⟩

theorem jump_same_mass (x : ℝ) :
    stair (Hilger.sigma cantorTime x) = stair x := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (stair_mono (Hilger.le_sigma _ _))
  obtain ⟨w,h1,h2⟩ := exists_between h
  have hw : w ∈ stair '' cantorSet := by
    rw [stair_surjective]
    exact ⟨(stair_range _).1.trans h1.le, h2.le.trans (stair_range _).2⟩
  obtain ⟨y,hy,rfl⟩ := hw
  have hxy : x < y := lt_of_not_ge fun hle => (not_le.mpr h1) (stair_mono hle)
  have hσ := Hilger.sigma_le cantorTime hy hxy
  exact (not_le.mpr h2) (stair_mono hσ)

/-- The first gap is crossed by Hilger differentiation and collapsed by mass. -/
theorem middle_jump : Hilger.sigma cantorTime (1/3) = 2/3 := by
  have hm : (2:ℝ)/3 ∈ cantorSet := by simpa using right_mem zero_mem_cantorSet
  refine Hilger.sigma_eq_of_next _ hm (by norm_num) ?_
  intro z hz h
  rcases split_cantor hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · linarith [(cantorSet_subset_unitInterval ht).2]
  · linarith [(cantorSet_subset_unitInterval ht).1]

theorem two_derivatives :
    HasMassDerivAt stair 1 (1/3) ∧ Hilger.HasDelta cantorTime stair 0 (1/3) := by
  have hx := left_mem one_mem
  refine ⟨mass_stair hx, ?_⟩
  have hσ : Hilger.sigma cantorTime (1/3) ≠ 1/3 := by rw [middle_jump]; norm_num
  exact (Hilger.scattered_iff (T := cantorTime) hx hσ).mpr
    ⟨stair_cont.continuousWithinAt, by rw [jump_same_mass _, mul_zero, add_zero]⟩

/-- Equal mass coordinates record precisely the identifications required for
a single-valued primitive in the mass coordinate. -/
def Compatible (f : ℝ → ℝ) : Prop :=
  ∀ u ∈ cantorSet, ∀ v ∈ cantorSet, stair u = stair v → f u = f v

/-- It suffices to check the two endpoints of each complementary gap. -/
theorem compatible_iff_jumps : Compatible f ↔
    ∀ u ∈ cantorSet, f u = f (Hilger.sigma cantorTime u) := by
  constructor
  · intro h u hu
    exact h u hu _ (Hilger.sigma_mem cantorTime hu) (jump_same_mass u).symm
  · intro h
    have hpair {u v : ℝ} (hu : u ∈ cantorSet) (hv : v ∈ cantorSet) (huv : u < v)
        (he : stair u = stair v) : f u = f v := by
      have heq := Hilger.sigma_eq_of_next cantorTime hv huv (fun _ hz hz' =>
        le_of_not_gt fun hz'' => plateau_interior hz' hz'' he hz)
      exact (h u hu).trans (congrArg f heq)
    intro u hu v hv he
    rcases lt_trichotomy u v with hlt|heq|hgt
    · exact hpair hu hv hlt he
    · rw [heq]
    · exact (hpair hv hu hgt he.symm).symm

/-- A nonconstant, locally constant function on the Cantor set. -/
def step (x : ℝ) : ℝ := if x < 1/2 then 0 else 1

theorem zero_step (hx : x ∈ cantorSet) : HasMassDerivAt step 0 x := by
  refine (hasMass_iff).mpr ⟨hx, tendsto_const_nhds.congr' ?_⟩
  rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · have h : u/3 < 1/2 := by linarith [(cantorSet_subset_unitInterval hu).2]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
    simp only [step, if_pos h, if_pos (show y < 1/2 from hy), sub_self, zero_div]
  · have h : 1/2 < (2+u)/3 := by linarith [(cantorSet_subset_unitInterval hu).1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
    simp only [step, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr (show 1/2 < y from hy).le), sub_self, zero_div]

theorem step_counterexample :
    (∀ x ∈ cantorSet, HasMassDerivAt step 0 x) ∧ step 0 ≠ step 1 ∧ ¬Compatible step := by
  refine ⟨fun _ => zero_step,by norm_num [step],fun hc => ?_⟩
  have h := hc _ (left_mem one_mem) _ (right_mem zero_mem_cantorSet)
    (by rw [stair_L le_rfl,stair_R le_rfl,stair_one,stair_zero,add_zero])
  norm_num [step] at h


/-- Comparison with an affine function of the staircase. At a gap the
compatibility condition takes over from the derivative estimate. -/
private theorem zero_le_start (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a < b)
    (hc : Compatible f) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x) : f b ≤ f a := by
  by_contra! h
  let ε := (f b - f a) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  let S := {x | x ∈ cantorSet ∩ Icc a b ∧ f x ≤ f a + ε * (stair x - stair a)}
  have hf : ContinuousOn f (cantorSet ∩ Icc a b) :=
    (show ContinuousOn f cantorSet from fun x hx => (hd x hx).continuous).mono inter_subset_left
  have hl : Continuous (fun x => f a + ε * (stair x - stair a)) :=
    continuous_const.add (continuous_const.mul (stair_cont.sub continuous_const))
  have hS : IsClosed S :=
    (isClosed_cantorSet.inter isClosed_Icc).isClosed_le hf hl.continuousOn
  have hn : S.Nonempty := ⟨a,⟨ha,left_mem_Icc.mpr hab.le⟩,by simp⟩
  have hu : BddAbove S := ⟨b,fun _ hy => hy.1.2.2⟩
  let u := sSup S
  have hm : u ∈ S := hS.csSup_mem hn hu
  have huC := hm.1.1
  have hau := hm.1.2.1
  have hline := hm.2
  have hub : u < b := by
    refine lt_of_le_of_ne hm.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have hh : ε*(stair b - stair a) ≤ ε :=
      mul_le_of_le_one_right he.le (by linarith [(stair_range b).2,(stair_range a).1])
    linarith [show 2*ε = f b - f a by unfold ε; ring]
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,huv⟩ := this
    exact (not_le.mpr huv) (le_csSup hu hv)
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  · haveI := Hilger.right_dense cantorTime hb hub hσ.symm
    have hsub : 𝓝[cantorTime.carrier ∩ Ioi u] u ≤ 𝓝[cantorSet \ {u}] u :=
      nhdsWithin_mono u (fun _ hy => ⟨hy.1, (show u < _ from hy.2).ne'⟩)
    have hs := ((hasMass_iff.mp (hd u huC)).2.mono_left hsub).eventually (gt_mem_nhds he)
    have hn' := (eventually_vary u).filter_mono hsub
    obtain ⟨v,⟨⟨⟨hv,hv'⟩,hvb⟩,hne⟩,hsl⟩ :=
      (((eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hn').and hs).exists
    change u < v at hv'
    change v < b at hvb
    have hp := sub_pos.mpr (lt_of_le_of_ne (stair_mono hv'.le) (Ne.symm hne))
    have hh : f v - f u < ε * (stair v - stair u) := (div_lt_iff₀ hp).mp hsl
    exact ⟨v,⟨⟨hv,hau.trans hv'.le,hvb.le⟩,by linarith⟩,hv'⟩
  · have hs := Hilger.sigma_mem cantorTime huC
    have heq := jump_same_mass u
    exact ⟨Hilger.sigma cantorTime u,
      ⟨⟨hs,hau.trans hσ.le,Hilger.sigma_le cantorTime hb hub⟩,by
        rw [hc _ hs _ huC heq,heq]
        exact hline⟩,hσ⟩

theorem zero_compatible (ha : a ∈ cantorSet) (hb : b ∈ cantorSet)
    (hc : Compatible f) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x) : f b = f a := by
  have he {u v : ℝ} (hu : u ∈ cantorSet) (hv : v ∈ cantorSet) (hlt : u < v) : f v = f u := by
    have hneg : Compatible (fun t => 0 - f t) :=
      fun _ hx _ hy h => congrArg (fun z => 0 - z) (hc _ hx _ hy h)
    have hdown := zero_le_start hu hv hlt hc hd
    have hup := zero_le_start hu hv hlt hneg (fun x hx =>
      ⟨hx,by simpa only [sub_zero] using
        (Staircase.hasD_const clock cantorSet x 0).sub (hd x hx).2⟩)
    linarith
  rcases lt_trichotomy a b with h|h|h
  · exact he ha hb h
  · rw [h]
  · exact (he hb ha h).symm

/-- A necessary and sufficient condition for recovery by integrating the
mass derivative. The derivative need only be continuous relative to the set. -/
theorem secondFTC_iff (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x) :
    Compatible f ↔ ∀ a ∈ cantorSet, ∀ b ∈ cantorSet, massIntegral g a b = f b - f a := by
  have flat {x y : ℝ} (he : stair x = stair y) : massIntegral g x y = 0 := by
    rw [mass_eq]
    exact Staircase.integral_flat (S := clock) he g
  constructor
  · intro hc a ha b hb
    have hi (x y : ℝ) : IntervalIntegrable g cantorMeasure x y := by
      rw [measure_eq]
      exact Staircase.intervalIntegrable_on isClosed_cantorSet carried hg x y
    have hh : Compatible (fun t => f t - massIntegral g a t) := by
      intro x hx y hy he
      have heq : massIntegral g a x + massIntegral g x y = massIntegral g a y :=
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
      rw [flat he, add_zero] at heq
      dsimp only
      rw [hc _ hx _ hy he,heq]
    have hv := zero_compatible ha hb hh (fun x hx => by
      simpa only [sub_self] using (hd x hx).sub (firstFTC hg a hx))
    rw [flat (x := a) rfl] at hv
    linarith
  · intro h x hx y hy he
    have hv := h x hx y hy
    rw [flat he] at hv
    exact (sub_eq_zero.mp hv.symm).symm

/-- The mass primitive therefore factors through the collapsed coordinate. -/
theorem mass_primitive_compatible (hg : ContinuousOn g cantorSet) (a : ℝ) :
    Compatible (massIntegral g a) := by
  refine (secondFTC_iff hg (fun _ hx => firstFTC hg a hx)).mpr ?_
  intro x _ y _
  have hi (u v : ℝ) : IntervalIntegrable g cantorMeasure u v := by
    rw [measure_eq]
    exact Staircase.intervalIntegrable_on isClosed_cantorSet carried hg u v
  exact (eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)))

end GK.Fractal
