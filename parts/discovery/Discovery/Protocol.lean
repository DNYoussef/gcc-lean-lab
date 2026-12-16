import Discovery.Wide
import Discovery.Faults

/-! Repeated trials with possible arbitrary replacement of entire records.
The calibration may vary from trial to trial. -/
noncomputable section
open Finset
namespace Discovery
variable {α β : Type*} {n e t : ℕ}

/-- Shared erasures, different explanations for arbitrary outliers. -/
def TrialCollision (R : α → β → Prop) (x z : α) (n e t : ℕ) : Prop :=
  ∃ E B C : Finset (Fin n), E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ y : Fin n → β,
      (∀ i, i ∉ E → i ∉ B → R x (y i)) ∧
      (∀ i, i ∉ E → i ∉ C → R z (y i))

theorem trial_iff {R : α → β → Prop} {x z : α} (hx : ∃ y, R x y) (hz : ∃ y, R z y) :
    TrialCollision R x z n e t ↔ n ≤ e+2*t ∨ ∃ y, R x y ∧ R z y := by
  constructor
  · rintro ⟨E,B,C,hE,hB,hC,y,a,b⟩
    by_cases h : n ≤ e + 2*t
    · exact .inl h
    have lt : (E ∪ (B ∪ C)).card < (univ : Finset (Fin n)).card := by
      have := card_union_le B C
      have := card_union_le E (B ∪ C)
      rw [card_univ,Fintype.card_fin]
      omega
    obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card lt
    simp only [mem_sdiff,mem_union,not_or] at hi
    exact .inr ⟨y i,a i hi.2.1 hi.2.2.1,b i hi.2.1 hi.2.2.2⟩
  · rintro (h|⟨y,a,b⟩)
    · obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hz
      obtain ⟨E,B,C,hE,hB,hC,cover⟩ :=
        split_budget (show (univ : Finset (Fin n)).card ≤ e+2*t by simpa)
      refine ⟨E,B,C,hE,hB,hC,fun i => if i ∈ B then v else u,?_,?_⟩
      · exact fun i _ a => by simpa only [if_neg a] using hu
      · intro i a b
        have bi := ((cover i (mem_univ _)).resolve_left a).resolve_right b
        simpa only [if_pos bi] using hv
    · exact ⟨∅,∅,∅,by simp,by simp,by simp,fun _ => y,fun _ _ _ => a,fun _ _ _ => b⟩

namespace Ring
open State Jet Real
variable {K ε u : ℝ}

def Robust (v : State → Jet) (ε : ℝ) (n e t : ℕ) : Prop :=
  ∀ i j, i ≠ j → ¬TrialCollision (Fits ε) (v i) (v j) n e t

theorem exact_fit (he : 0 ≤ ε) (x : Jet) : Fits ε x x := by
  refine ⟨⟨1,1,1⟩,?_,1,1,one_pos,one_pos,?_⟩
  · have d : 1-ε ≤ 1 ∧ 1 ≤ 1+ε := ⟨by linarith,by linarith⟩
    exact ⟨d,d,d⟩
  · ext <;> simp [scale,Jet.mul]

theorem robust_iff (v : State → Jet) (he : 0 ≤ ε) :
    Robust v ε n e t ↔ e+2*t < n ∧ Separates v ε := by
  have test (i j : State) := trial_iff (n := n) (e := e) (t := t)
    (R := Fits ε) (x := v i) (z := v j)
    ⟨_,exact_fit he _⟩ ⟨_,exact_fit he _⟩
  constructor
  · intro h
    refine ⟨lt_of_not_ge fun ge => h A B (by decide) ((test A B).mpr (.inl ge)),?_⟩
    exact fun i j ne p => h i j ne ((test i j).mpr (.inr p))
  · rintro ⟨a,b⟩ i j ne h
    exact ((test i j).mp h).elim (not_le.mpr a) (b i j ne)

/-- The full experimental design threshold, including the equality cases. -/
theorem optimal_robust (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    (∃ u, 0 ≤ cos u ∧ cos u < 1 ∧ Robust (pulse K u) ε n e t) ↔
      e+2*t < n ∧ stretch ε ^ 4 < (1+best)/(1-best) := by
  rw [← best_threshold hk he le, ← optimal hk he le]
  constructor
  · rintro ⟨v,p,q,h⟩
    obtain ⟨a,b⟩ := (robust_iff _ he).mp h
    exact ⟨a,v,p,q,b⟩
  · rintro ⟨a,v,p,q,b⟩
    exact ⟨v,p,q,(robust_iff _ he).mpr ⟨a,b⟩⟩

theorem wide_robust (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Robust (pulse K (arccos (wideCos ε))) ε n e t ↔ e+2*t < n := by
  rw [robust_iff _ he,and_iff_left (wide_works hk he le)]
end Ring
end Discovery
