import GrossmanKatz
import Mathlib.Topology.Instances.CantorSet

/-!
# Cantor's singular staircase, constructed by uniform approximation

The approximating functions are saturated outside [0,1]. The refinement rule
halves their difference uniformly, as one of its two arguments is saturated.
The limiting function is constant in every gap of the Cantor set and still
maps the set onto [0,1]. It cannot be a bijective GK generator on that set.
-/
noncomputable section
open Filter Set Topology
namespace GK.Fractal

def approx : ℕ → ℝ → ℝ
  | 0 => fun x => min 1 (max 0 x)
  | n+1 => fun x => (approx n (3*x) + approx n (3*x-2))/2

theorem approx_cont (n : ℕ) : Continuous (approx n) := by
  induction n with
  | zero => rw [approx]; fun_prop
  | succ n ih => rw [approx]; fun_prop

theorem approx_mono (n : ℕ) : Monotone (approx n) := by
  induction n with
  | zero => intro x y h; simp only [approx]; gcongr
  | succ n ih =>
    intro x y h
    rw [approx]
    exact div_le_div_of_nonneg_right (add_le_add (ih (by linarith)) (ih (by linarith))) (by norm_num)

variable {x y : ℝ}

theorem approx_left (n : ℕ) (hx : x ≤ 0) : approx n x = 0 := by
  induction n generalizing x with
  | zero => simp [approx, max_eq_left hx]
  | succ n ih =>
    simp only [approx, ih (by linarith : 3*x ≤ 0), ih (by linarith : 3*x-2 ≤ 0)]
    norm_num

theorem approx_right (n : ℕ) (hx : 1 ≤ x) : approx n x = 1 := by
  induction n generalizing x with
  | zero => simp only [approx, min_eq_left (hx.trans (le_max_right (0:ℝ) x))]
  | succ n ih =>
    simp only [approx, ih (by linarith : 1 ≤ 3*x), ih (by linarith : 1 ≤ 3*x-2)]
    norm_num

theorem approx_range (n : ℕ) (x : ℝ) : approx n x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 0 with h|h
  · simp [approx_left n h]
  rcases le_total 1 x with h'|h'
  · simp [approx_right n h']
  exact ⟨(approx_left n (x := 0) le_rfl).symm.le.trans (approx_mono n h),
    (approx_mono n h').trans (approx_right n le_rfl).le⟩

theorem approx_step (x : ℝ) (n : ℕ) :
    dist (approx n x) (approx (n+1) x) ≤ 1 * (1/2:ℝ)^n := by
  simp only [Real.dist_eq, one_mul]
  induction n generalizing x with
  | zero =>
    have hu := approx_range 0 x
    have hv := approx_range 1 x
    rw [pow_zero, abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  | succ n ih =>
    change |(approx n (3*x) + approx n (3*x-2))/2 -
      (approx (n+1) (3*x) + approx (n+1) (3*x-2))/2| ≤ _
    rw [pow_succ]
    rcases le_total x (2/3) with h|h
    · have h0 : 3*x-2 ≤ 0 := by linarith
      rw [approx_left n h0, approx_left (n+1) h0, add_zero, add_zero,
        ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x)]
    · have h1 : 1 ≤ 3*x := by linarith
      rw [approx_right n h1, approx_right (n+1) h1, ← sub_div,
        add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x-2)]

theorem approx_exists (x : ℝ) : ∃ z, Tendsto (fun n => approx n x) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) 1 (by norm_num) (approx_step x))

def stair (x : ℝ) := Classical.choose (approx_exists x)

theorem tendsto_stair (x : ℝ) : Tendsto (fun n => approx n x) atTop (𝓝 (stair x)) :=
  Classical.choose_spec (approx_exists x)

theorem stair_uniform : TendstoUniformly approx stair atTop := by
  have ht : Tendsto (fun n : ℕ => 1 * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (1:ℝ)).div_const (1-1/2)
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2:ℝ) 1 (by norm_num)
    (approx_step x) (tendsto_stair x) n).trans_lt hn

theorem stair_cont : Continuous stair :=
  stair_uniform.continuous (Eventually.of_forall approx_cont).frequently

theorem stair_mono : Monotone stair := fun x y h =>
  le_of_tendsto_of_tendsto (tendsto_stair x) (tendsto_stair y)
    (Eventually.of_forall fun n => approx_mono n h)

theorem stair_le_zero (hx : x ≤ 0) : stair x = 0 :=
  tendsto_nhds_unique (tendsto_stair x) (tendsto_const_nhds.congr (fun n => (approx_left n hx).symm))

theorem stair_ge_one (hx : 1 ≤ x) : stair x = 1 :=
  tendsto_nhds_unique (tendsto_stair x) (tendsto_const_nhds.congr (fun n => (approx_right n hx).symm))

@[simp] theorem stair_zero : stair 0 = 0 := stair_le_zero le_rfl
@[simp] theorem stair_one : stair 1 = 1 := stair_ge_one le_rfl

theorem stair_range (x : ℝ) : stair x ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_stair x) (Eventually.of_forall fun n => approx_range n x)

theorem refinement (x : ℝ) : stair x = (stair (3*x) + stair (3*x-2))/2 := by
  have ht := ((tendsto_stair (3*x)).add (tendsto_stair (3*x-2))).div_const 2
  exact tendsto_nhds_unique ((tendsto_stair x).comp (tendsto_add_atTop_nat 1)) ht

theorem stair_L (hx : x ≤ 1) : stair (x/3) = stair x / 2 := by
  rw [refinement, show 3*(x/3) = x by ring, stair_le_zero (show x-2 ≤ 0 by linarith), add_zero]

theorem stair_R (hx : 0 ≤ x) : stair ((2+x)/3) = (1+stair x)/2 := by
  rw [refinement, show 3*((2+x)/3) = 2+x by ring, add_sub_cancel_left,
    stair_ge_one (show 1 ≤ 2+x by linarith)]

theorem stair_gap (hx : x ∈ Icc (1/3:ℝ) (2/3)) : stair x = 1/2 := by
  rw [refinement, stair_ge_one (show 1 ≤ 3*x by linarith [hx.1]),
    stair_le_zero (show 3*x-2 ≤ 0 by linarith [hx.2]), add_zero]

theorem left_mem (hx : x ∈ cantorSet) : x/3 ∈ cantorSet := by
  refine mem_iInter.mpr (fun n => ?_)
  cases n with
  | zero =>
    obtain ⟨h,k⟩ := cantorSet_subset_unitInterval hx
    exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inl ⟨x,mem_iInter.mp hx n,rfl⟩

theorem right_mem (hx : x ∈ cantorSet) : (2+x)/3 ∈ cantorSet := by
  refine mem_iInter.mpr (fun n => ?_)
  cases n with
  | zero =>
    obtain ⟨h,k⟩ := cantorSet_subset_unitInterval hx
    exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inr ⟨x,mem_iInter.mp hx n,rfl⟩

theorem one_mem : (1:ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih => exact Or.inr ⟨1,ih,by norm_num⟩

private theorem pre_bounds (n : ℕ) (hx : x ∈ preCantorSet n) : x ∈ Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rcases hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;> obtain ⟨h,k⟩ := ih hu <;>
      constructor <;> dsimp <;> linarith

theorem split_cantor (hx : x ∈ cantorSet) :
    (∃ t ∈ cantorSet, x = t/3) ∨ (∃ t ∈ cantorSet, x = (2+t)/3) := by
  rcases le_total x (1/2) with h|h
  · refine Or.inl ⟨3*x, mem_iInter.mpr fun n => ?_, by ring⟩
    rcases mem_iInter.mp hx (n+1) with ⟨u,hu,he⟩|⟨u,hu,he⟩ <;> dsimp at he
    · rwa [show 3*x = u by linarith]
    · linarith [(pre_bounds n hu).1]
  · refine Or.inr ⟨3*x-2, mem_iInter.mpr fun n => ?_, by ring⟩
    rcases mem_iInter.mp hx (n+1) with ⟨u,hu,he⟩|⟨u,hu,he⟩ <;> dsimp at he
    · linarith [(pre_bounds n hu).2]
    · rwa [show 3*x-2 = u by linarith]

theorem stair_not_injective : ¬ Set.InjOn stair cantorSet := by
  intro he
  have h := he (left_mem one_mem) (right_mem zero_mem_cantorSet)
    (by rw [stair_L le_rfl,stair_R le_rfl,stair_one,stair_zero,add_zero])
  norm_num at h


theorem stair_modulus (n : ℕ) (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ) (hy : y ∈ cantorSet)
    (h : |x-y| < (1/3:ℝ)^n) : |stair x - stair y| ≤ (1/2:ℝ)^n := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, abs_le]
    constructor <;> linarith [(stair_range x).1, (stair_range x).2,
      (stair_range y).1, (stair_range y).2]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    have hsmall := pow_le_one₀ (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) (n := n)
    rw [abs_lt] at h
    rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;>
      rcases split_cantor hy with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · rw [stair_L (cantorSet_subset_unitInterval hu).2, stair_L (cantorSet_subset_unitInterval hv).2,
        ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih u hu v hv (abs_lt.mpr (by constructor <;> linarith [h.1,h.2]))]
    · linarith [h.1, (cantorSet_subset_unitInterval hu).2, (cantorSet_subset_unitInterval hv).1]
    · linarith [h.2, (cantorSet_subset_unitInterval hu).1, (cantorSet_subset_unitInterval hv).2]
    · rw [stair_R (cantorSet_subset_unitInterval hu).1, stair_R (cantorSet_subset_unitInterval hv).1,
        ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih u hu v hv (abs_lt.mpr (by constructor <;> linarith [h.1,h.2]))]

/-- A point omitted by the nth prefractal lies on a plateau. Its value is
already attained on the limiting Cantor set, even outside the unit interval. -/
private theorem plateau_aux (n : ℕ) (hx : x ∉ preCantorSet n) :
    (∃ t ∈ cantorSet, stair t = stair x) ∧ ∀ᶠ y in 𝓝 x, stair y = stair x := by
  induction n generalizing x with
  | zero =>
    exact (not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx)).elim
      (fun h => by
        have ht := lt_of_not_ge h
        rw [stair_le_zero ht.le]
        exact ⟨⟨0,zero_mem_cantorSet,stair_zero⟩,
          (show ∀ᶠ y in 𝓝 x, y < 0 from gt_mem_nhds ht).mono fun _ he => stair_le_zero he.le⟩)
      (fun h => by
        have ht := lt_of_not_ge h
        rw [stair_ge_one ht.le]
        exact ⟨⟨1,one_mem,stair_one⟩,(show ∀ᶠ y in 𝓝 x, 1 < y from lt_mem_nhds ht).mono fun _ he => stair_ge_one he.le⟩)
  | succ n ih =>
    have hl : 3*x ∉ preCantorSet n := fun h => hx (Or.inl ⟨3*x,h,by dsimp; ring⟩)
    have hr : 3*x-2 ∉ preCantorSet n := fun h => hx (Or.inr ⟨3*x-2,h,by dsimp; ring⟩)
    obtain ⟨⟨u,hu,he⟩,hlu⟩ := ih hl
    obtain ⟨⟨v,hv,hf⟩,hrv⟩ := ih hr
    constructor
    · rcases le_total x (2/3) with ht|ht
      · refine ⟨u/3, left_mem hu, ?_⟩
        rw [stair_L (cantorSet_subset_unitInterval hu).2, he, refinement x,
          stair_le_zero (show 3*x-2 ≤ 0 by linarith), add_zero]
      · refine ⟨(2+v)/3, right_mem hv, ?_⟩
        rw [stair_R (cantorSet_subset_unitInterval hv).1, hf, refinement x,
          stair_ge_one (show 1 ≤ 3*x by linarith)]
    · have h1 : Tendsto (fun y : ℝ => 3*y) (𝓝 x) (𝓝 (3*x)) := (continuous_const.mul continuous_id : Continuous (fun y : ℝ => 3*y)).continuousAt
      have h2 : Tendsto (fun y : ℝ => 3*y-2) (𝓝 x) (𝓝 (3*x-2)) := h1.sub_const 2
      filter_upwards [h1.eventually hlu,h2.eventually hrv] with y ha hb
      rw [refinement y,refinement x, ha,hb]

theorem plateau (hx : x ∉ cantorSet) :
    (∃ t ∈ cantorSet, stair t = stair x) ∧ ∀ᶠ y in 𝓝 x, stair y = stair x := by
  rw [cantorSet, mem_iInter] at hx
  obtain ⟨n,hn⟩ := not_forall.mp hx
  exact plateau_aux n hn

theorem stair_surjective : stair '' cantorSet = Icc (0:ℝ) 1 := by
  refine Set.Subset.antisymm (image_subset_iff.mpr (fun x _ => stair_range x)) ?_
  intro y hy
  have hi := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) stair_cont.continuousOn
  rw [stair_zero,stair_one] at hi
  obtain ⟨x,_,he⟩ := hi hy
  rw [← he]
  by_cases h : x ∈ cantorSet
  · exact ⟨x,h,rfl⟩
  exact (plateau h).1

theorem many_scales (n : ℕ) (hx : x ∈ cantorSet) :
    ∃ y ∈ cantorSet, stair y ≠ stair x ∧ |x-y| ≤ (1/3:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    obtain ⟨ha,hb⟩ := cantorSet_subset_unitInterval hx
    by_cases h : stair 0 = stair x
    · refine ⟨1,one_mem, ?_, ?_⟩
      · rw [← h, stair_zero, stair_one]; norm_num
      · rw [pow_zero, abs_le]; constructor <;> linarith
    · exact ⟨0,zero_mem_cantorSet,h,by rwa [sub_zero,abs_of_nonneg ha,pow_zero]⟩
  | succ n ih =>
    rw [pow_succ]
    rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;>
      obtain ⟨v,hv,he,hv'⟩ := ih hu
    · refine ⟨v/3,left_mem hv, ?_, ?_⟩
      · rw [stair_L (cantorSet_subset_unitInterval hv).2,stair_L (cantorSet_subset_unitInterval hu).2]
        exact fun hh => he (by linarith)
      · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith
    · refine ⟨(2+v)/3,right_mem hv, ?_, ?_⟩
      · rw [stair_R (cantorSet_subset_unitInterval hv).1,stair_R (cantorSet_subset_unitInterval hu).1]
        exact fun hh => he (by linarith)
      · rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith

theorem varying_neBot (hx : x ∈ cantorSet) :
    (𝓝[cantorSet ∩ {y | stair y ≠ stair x}] x).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1:ℝ)/3 < 1 by norm_num)
  obtain ⟨y,hy,hne,hxy⟩ := many_scales n hx
  exact ⟨y,⟨hy,hne⟩,by rw [Real.dist_eq]; exact hxy.trans_lt hn⟩

theorem plateau_interior {a b : ℝ} (ha : a < x) (hb : x < b) (he : stair a = stair b) :
    x ∉ cantorSet := by
  intro hx
  haveI := varying_neBot hx
  obtain ⟨y,⟨_,hy⟩,hy'⟩ := ((eventually_mem_nhdsWithin (s := cantorSet ∩ {y | stair y ≠ stair x}) (a := x)).and
    (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds ha hb))).exists
  exact hy (le_antisymm ((stair_mono hy'.2.le).trans (he.symm.le.trans (stair_mono ha.le)))
    ((stair_mono hb.le).trans (he.ge.trans (stair_mono hy'.1.le))))

theorem eventually_vary (x : ℝ) :
    ∀ᶠ y in 𝓝[cantorSet \ {x}] x, stair y ≠ stair x := by
  by_cases hl : ∃ a < x, stair a = stair x
  · obtain ⟨a,ha,h⟩ := hl
    by_cases hx : x ∈ cantorSet
    · filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
        with y hy hy' he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact plateau_interior hy' hxy h hy.1
      · exact plateau_interior ha hxy (h.trans he.symm) hx
    · filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isClosed_cantorSet.isOpen_compl.mem_nhds hx)]
        with y hy hy' using (hy' hy.1).elim
  · by_cases hr : ∃ b > x, stair b = stair x
    · obtain ⟨b,hb,h⟩ := hr
      filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
        with y hy hy' he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact hl ⟨y,hxy,he⟩
      · exact plateau_interior hxy hy' h.symm hy.1
    · filter_upwards [eventually_mem_nhdsWithin] with y hy he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact hl ⟨y,hxy,he⟩
      · exact hr ⟨y,hxy,he⟩

end GK.Fractal
