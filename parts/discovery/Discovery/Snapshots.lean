import Discovery.Pairs
import Mathlib.Tactic.LinearCombination

/-! Derivative-free two-site protocol. The first actuator advances sites
1 and 2, the second advances sites 2 and 3. Read Q immediately. -/
noncomputable section
open Real Finset
namespace Discovery.Ring
open State

def snapshot (u : ℝ) : State → Bool → ℝ
  | A, false => Q u (π/2+u) π (π+π/2)
  | A, true  => Q 0 (π/2+u) (π+u) (π+π/2)
  | B, false => Q u (π+u) 0 π
  | B, true  => Q 0 (π+u) u π
  | C, false => Q u u π π
  | C, true  => Q 0 u (π+u) π

def amplitude (u : ℝ) := (1-cos u)/4

theorem snapshot_eq (u : ℝ) (i : State) (w : Bool) :
    snapshot u i w = code (2*amplitude u) i w := by
  cases i <;> cases w <;>
    simp only [snapshot,code,Q,X,Y,amplitude,sin_add,cos_add,sin_zero,cos_zero,
      sin_pi,cos_pi,sin_pi_div_two,cos_pi_div_two]
  · linear_combination (1:ℝ)/8 * sin_sq_add_cos_sq u
  · linear_combination (1:ℝ)/8 * sin_sq_add_cos_sq u
  · ring
  · ring
  · linear_combination (1:ℝ)/4 * sin_sq_add_cos_sq u
  · ring

theorem slope_redundant (K : ℝ) (i : State) (w : Bool) :
    readout K i w = 2*K*snapshot (π/2) i w := by
  rw [readout_eq,snapshot_eq]
  cases i <;> cases w <;> simp only [code,amplitude,cos_pi_div_two] <;> ring

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {w : ι → Bool} {u g η : ℝ} {e t : ℕ}

/-- Raw additive error. Positions with arbitrary readings may differ
between explanations. A missing reading has one shared location. -/
def Overlap (s : Finset ι) (x z : ι → ℝ) (η : ℝ) (e t : ℕ) : Prop :=
  ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ y : ι → ℝ,
      (∀ i ∈ s, i ∉ E → i ∉ B → |y i-x i| ≤ η) ∧
      (∀ i ∈ s, i ∉ E → i ∉ C → |y i-z i| ≤ η)

theorem overlap_iff {x z : ι → ℝ} (hη : 0 ≤ η) :
    Overlap s x z η e t ↔ ∃ d : Finset ι, d.card ≤ e+2*t ∧
      ∀ i ∈ s \ d, |x i-z i| ≤ 2*η := by
  constructor
  · rintro ⟨E,B,C,hE,hB,hC,y,p,q⟩
    refine ⟨E ∪ (B ∪ C),?_,?_⟩
    · have := card_union_le B C
      have := card_union_le E (B ∪ C)
      omega
    · intro i hi
      simp only [mem_sdiff,mem_union,not_or] at hi
      have a := abs_le.mp (p i hi.1 hi.2.1 hi.2.2.1)
      have b := abs_le.mp (q i hi.1 hi.2.1 hi.2.2.2)
      rw [abs_le]; constructor <;> linarith
  · rintro ⟨d,hd,h⟩
    obtain ⟨E,B,C,hE,hB,hC,cover⟩ := split_budget hd
    refine ⟨E,B,C,hE,hB,hC,fun i =>
      if i ∈ B then z i else if i ∈ C then x i else (x i+z i)/2,?_,?_⟩
    · intro i hi a b
      simp only [if_neg b]
      by_cases c : i ∈ C
      · rwa [if_pos c,sub_self,abs_zero]
      have r := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,fun k =>
        ((cover i k).resolve_left a).elim b c⟩))
      rw [if_neg c,abs_le]; constructor <;> linarith
    · intro i hi a c
      simp only [if_neg c]
      by_cases b : i ∈ B
      · rwa [if_pos b,sub_self,abs_zero]
      have r := abs_le.mp (h i (mem_sdiff.mpr ⟨hi,fun k =>
        ((cover i k).resolve_left a).elim b c⟩))
      rw [if_neg b,abs_le]; constructor <;> linarith

/-- Gain is constant over the experiment, unknown and bounded below by g.
The two competing candidate explanations may fit different gains. -/
def SnapshotWorks (s : Finset ι) (w : ι → Bool) (u g η : ℝ) (e t : ℕ) : Prop :=
  ∀ a b : State, a ≠ b → ∀ p q : ℝ, g ≤ p → g ≤ q →
    ¬ Overlap s (fun i => p * snapshot u a (w i)) (fun i => q * snapshot u b (w i)) η e t

/-- On the two-location menu one snapshot at each position suffices in
the absence of faults. The noise threshold and both counts are sharp. -/
theorem snapshot_iff (hg : 0 < g) (hη : 0 ≤ η) :
    SnapshotWorks s w u g η e t ↔
      2*η < g*amplitude u ∧ ∀ v : Bool, e+2*t < (s.filter fun i => w i = v).card := by
  have amp : 0 ≤ amplitude u := div_nonneg (sub_nonneg.mpr (cos_le_one u)) (by norm_num)
  have a (v : Bool) : snapshot u A v = amplitude u := by
    rw [snapshot_eq]; cases v <;> simp [code]
  have b (v : Bool) : snapshot u B v = 0 := by
    rw [snapshot_eq]; cases v <;> simp [code]
  have c : snapshot u C false = 2 * amplitude u := by rw [snapshot_eq]; rfl
  have c' : snapshot u C true = 0 := by rw [snapshot_eq]; rfl
  constructor
  · intro H
    constructor
    · by_contra! bad
      apply H A B (by decide) g g le_rfl le_rfl
      rw [overlap_iff hη]
      refine ⟨∅,by simp,fun i _ => ?_⟩
      simpa only [a,b,mul_zero,sub_zero,abs_of_nonneg (mul_nonneg hg.le amp)] using bad
    · intro v
      by_contra! small
      cases v
      · apply H B C (by decide) g g le_rfl le_rfl
        rw [overlap_iff hη]
        refine ⟨_,small,fun i hi => ?_⟩
        obtain ⟨si,ni⟩ := mem_sdiff.mp hi
        have wi : w i = true := Bool.eq_true_of_not_eq_false
          (fun h => ni (mem_filter.mpr ⟨si,h⟩))
        simp only [wi,b,c',mul_zero,sub_zero,abs_zero]; linarith
      · apply H A C (by decide) (2*g) g (by linarith) le_rfl
        rw [overlap_iff hη]
        refine ⟨_,small,fun i hi => ?_⟩
        obtain ⟨si,ni⟩ := mem_sdiff.mp hi
        have wi : w i = false := Bool.eq_false_of_not_eq_true
          (fun h => ni (mem_filter.mpr ⟨si,h⟩))
        simp only [wi,a,c,abs_le]; constructor <;> linarith
  · rintro ⟨gap,counts⟩ i j ne p q hp hq H
    obtain ⟨d,hd,h⟩ := (overlap_iff hη).mp H
    have rem (v : Bool) :
        |p * snapshot u i v - q * snapshot u j v| ≤ 2*η := by
      obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt (counts v))
      obtain ⟨sk,nk⟩ := mem_sdiff.mp hk
      obtain ⟨k',wk⟩ := mem_filter.mp sk
      rw [← wk]
      exact h k (mem_sdiff.mpr ⟨k',nk⟩)
    have f := abs_le.mp (rem false)
    have t' := abs_le.mp (rem true)
    have pp := mul_le_mul_of_nonneg_right hp amp
    have qq := mul_le_mul_of_nonneg_right hq amp
    cases i <;> cases j <;> first | exact ne rfl | (simp only [a,b,c,c'] at f t'; linarith)

/-- Half-turns give the best possible amplitude. The error equality
case always permits an ambiguous pair. -/
theorem optimal_snapshots (hg : 0 < g) (hη : 0 ≤ η) :
    (∃ u, SnapshotWorks s w u g η e t) ↔
      η < g/4 ∧ ∀ v : Bool, e+2*t < (s.filter fun i => w i = v).card := by
  constructor
  · rintro ⟨u,H⟩
    obtain ⟨a,b⟩ := (snapshot_iff hg hη).mp H
    have up : amplitude u ≤ 1/2 := by unfold amplitude; linarith [neg_one_le_cos u]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left up hg.le],b⟩
  · rintro ⟨a,b⟩
    refine ⟨π,(snapshot_iff hg hη).mpr ⟨?_,b⟩⟩
    rw [amplitude,cos_pi]; linarith
end Discovery.Ring
