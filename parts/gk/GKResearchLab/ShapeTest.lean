import GKRelatives.Dimension

/-!
# Comparing positive responses when the global gain is unknown

The two hypotheses may have different gains, each constant across observations.
Normalize the first to one. The instrument errors are relative to each noiseless
reading. Overlap includes equality at the endpoints of the error intervals.
-/

noncomputable section
open Finset
namespace GK.ShapeTest
variable {ι : Type*} {s : Finset ι} {x z : ι → ℝ} {ε : ℝ}

def Confusable (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ y : ι → ℝ, ∀ i ∈ s,
    |y i - x i| ≤ ε * x i ∧ |y i - c * z i| ≤ ε * (c * z i)

/-- An unknown gain corresponds to intersecting closed intervals for its value. -/
theorem intervals (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s,
      (1-ε)*x i/((1+ε)*z i) ≤ c ∧ c ≤ (1+ε)*x i/((1-ε)*z i) := by
  have hm : 0 < 1-ε := sub_pos.mpr he'
  have hp : 0 < 1+ε := by positivity
  constructor
  · rintro ⟨c,hc,y,hy⟩
    refine ⟨c,hc,fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := hy i hi
    rw [abs_le] at h1 h2
    rw [div_le_iff₀ (mul_pos hp (hz i hi)), le_div_iff₀ (mul_pos hm (hz i hi))]
    constructor <;> linarith
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun i => max ((1-ε)*x i) ((1-ε)*(c*z i)), fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := h i hi
    rw [div_le_iff₀ (mul_pos hp (hz i hi))] at h1
    rw [le_div_iff₀ (mul_pos hm (hz i hi))] at h2
    have a := mul_nonneg he (hx i hi).le
    have b := mul_nonneg he (mul_pos hc (hz i hi)).le
    have p := le_max_left ((1-ε)*x i) ((1-ε)*(c*z i))
    have q := le_max_right ((1-ε)*x i) ((1-ε)*(c*z i))
    rw [abs_le, abs_le]
    refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
    · rw [sub_le_iff_le_add, max_le_iff]
      constructor <;> linarith
    · rw [sub_le_iff_le_add, max_le_iff]
      constructor <;> linarith

/-- The common-gain uncertainty cancels. The test involves cross-products
only, so exact rational enclosures of the signals can be used directly. -/
theorem confusable_iff (hs : s.Nonempty) (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∀ i ∈ s, ∀ j ∈ s,
      (1-ε)^2 * x i * z j ≤ (1+ε)^2 * x j * z i := by
  have hm : 0 < 1-ε := sub_pos.mpr he'
  have hp : 0 < 1+ε := by positivity
  let L := fun i => (1-ε)*x i/((1+ε)*z i)
  let U := fun i => (1+ε)*x i/((1-ε)*z i)
  have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      L i ≤ U j ↔ (1-ε)^2 * x i * z j ≤ (1+ε)^2 * x j * z i := by
    unfold L U
    rw [div_le_div_iff₀ (mul_pos hp (hz i hi)) (mul_pos hm (hz j hj))]
    ring_nf
  rw [intervals he he' hx hz]
  constructor
  · rintro ⟨c,_,hc⟩ i hi j hj
    exact (eq i hi j hj).mp ((hc i hi).1.trans (hc j hj).2)
  · intro h
    obtain ⟨k,hk,hmx⟩ := s.exists_max_image L hs
    exact ⟨L k, div_pos (mul_pos hm (hx k hk)) (mul_pos hp (hz k hk)), fun i hi =>
      ⟨hmx i hi, (eq k hk i hi).mpr (h k hk i hi)⟩⟩

/-- A single observation cannot distinguish the two responses, even at zero noise. -/
theorem singleton (i : ι) (he : 0 ≤ ε) (he' : ε < 1) (hx : 0 < x i) (hz : 0 < z i) :
    Confusable {i} x z ε := by
  apply (confusable_iff (singleton_nonempty _) he he' (by simpa) (by simpa)).mpr
  simp only [mem_singleton, forall_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith : (1-ε)^2 ≤ (1+ε)^2) hx.le) hz.le

/-- If two signals can be separated at a given noise level, some two samples
already separate this pair. Different pairs may need different times. -/
theorem two_suffice [DecidableEq ι] (hs : s.Nonempty) (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i)
    (h : ¬Confusable s x z ε) :
    ∃ i ∈ s, ∃ j ∈ s, ¬Confusable {i,j} x z ε := by
  rw [confusable_iff hs he he' hx hz] at h
  push_neg at h
  obtain ⟨i,hi,j,hj,h⟩ := h
  have sub : ({i,j} : Finset ι) ⊆ s := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hi
    · exact hj
  refine ⟨i,hi,j,hj,?_⟩
  rw [confusable_iff (insert_nonempty _ _) he he'
    (fun a ha => hx a (sub ha)) (fun a ha => hz a (sub ha))]
  exact fun p => (not_le.mpr h) (p i (by simp) j (by simp))

end GK.ShapeTest
