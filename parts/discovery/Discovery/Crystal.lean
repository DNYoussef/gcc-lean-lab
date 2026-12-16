import Discovery.Faults
import Synergetics.VacancyHistory

/-! Recovering a single vacancy at every scale. Walk totals are the original
natural numbers cast to reals. Round zero supplies the gain reference. -/
noncomputable section
open Finset GK.ShapeTest Synergetics.FCC Synergetics.FCC.History Synergetics.Vacancy
namespace Discovery.Crystal
variable {m n e t : ℕ} {p q : Point}

def signal (m : ℕ) (p : Point) (i : ℕ) : ℝ := deleted m p i

theorem signal_nonneg (m : ℕ) (p : Point) (i : ℕ) : 0 ≤ signal m p i :=
  Nat.cast_nonneg _

private theorem first_pos (hq : Inside m q) (ne : q ≠ p) : 0 < signal m p 0 := by
  have qin := (mem_crystal m q).mpr hq
  have h : 0 < deleted m p 0 := by
    unfold deleted Graph.remaining
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨q,qin,by simp [Graph.avoid,ne]⟩
  unfold signal
  exact_mod_cast h

/-- Even without known gain, the unaltered integer histories distinguish
precisely the same pairs as the original test. This includes short prefixes. -/
theorem clean_iff (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    Confusable (range (n+1)) (signal m p) (signal m q) 0 ↔ SameDeletion m n p q := by
  constructor
  · rintro ⟨c,_,y,hy⟩
    by_cases eq : p = q
    · subst q
      exact fun _ _ => rfl
    have rel (i : ℕ) (hi : i ≤ n) : signal m p i = c * signal m q i := by
      have h := hy i (mem_range.mpr (by omega))
      simp only [zero_mul,abs_nonpos_iff,sub_eq_zero] at h
      exact h.1.symm.trans h.2
    have h0 := (deletion_iff_walks hm hp hq 0).mpr
      (by intro i hi; have : i = 0 := (by omega); simp [this,walks,hp,hq]) 0 (le_refl _)
    have equal : signal m p 0 = signal m q 0 := by unfold signal; rw [h0]
    have pos := first_pos hp eq
    have hc : c = 1 := by
      apply mul_right_cancel₀ pos.ne'
      rw [one_mul,← rel 0 (Nat.zero_le n),equal]
    intro i hi
    have r := rel i hi
    rw [hc,one_mul] at r
    unfold signal at r
    exact_mod_cast r
  · intro h
    apply proportional (c := 1) le_rfl (fun i _ => signal_nonneg m p i) one_pos
    intro i hi
    rw [one_mul,signal,signal,h i (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Uniform replication at the sharp geometric depth. -/
theorem orbit_iff {r : ℕ} (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    (hr : e + 2*t < r) :
    Collision (range (depth m+1) ×ˢ (univ : Finset (Fin r)))
      (fun i => signal m p i.1) (fun i => signal m q i.1) 0 e t ↔ SameOrbit m p q := by
  rw [copies_iff hr le_rfl (fun i _ => signal_nonneg m p i)
    (fun i _ => signal_nonneg m q i),clean_iff hm hp hq]
  exact deletion_iff_orbit hm hp hq

/-- A schedule may repeat a given walk length at arbitrary slots. -/
def Identifies {ι : Type*} [DecidableEq ι] (m : ℕ) (s : Finset ι) (round : ι → ℕ)
    (ε : ℝ) (e t : ℕ) : Prop :=
  ∀ p q, Inside m p → Inside m q →
    Collision s (fun i => signal m p (round i)) (fun i => signal m q (round i)) ε e t →
      key p = key q

/-- Any identifying schedule ending by the earliest possible depth must
invest strictly more than the entire fault budget at that last round. -/
theorem terminal_necessary {ι : Type*} [DecidableEq ι] {s : Finset ι} {round : ι → ℕ}
    {ε : ℝ} (hm : 0 < m) (he : 0 ≤ ε) (h : ∀ i ∈ s, round i ≤ depth m)
    (H : Identifies m s round ε e t) :
    e + 2*t < (s.filter fun i => round i = depth m).card := by
  by_contra! small
  have pos : 0 < depth m := by unfold depth; omega
  apply (deletion_sharp hm).2 (depth m - 1) (by omega)
  intro p q hp hq prev
  apply H p q hp hq
  rw [collision_iff_trim he (fun i _ => signal_nonneg m p (round i))
    (fun i _ => signal_nonneg m q (round i))]
  refine ⟨_,small,proportional he (fun i _ => signal_nonneg m p (round i)) one_pos ?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have ne : round i ≠ depth m := fun e' => b (mem_filter.mpr ⟨a,e'⟩)
  have hh := h i a
  simp only [one_mul,signal,prev (round i) (by omega)]

/-- At zero ordinary noise, both the depth and the uniform replication
threshold are necessary and sufficient, for prefixes up to the first sharp depth. -/
theorem replication_iff {r : ℕ} (hm : 0 < m) (hn : n ≤ depth m) :
    Identifies m (range (n+1) ×ˢ (univ : Finset (Fin r))) Prod.fst 0 e t ↔
      n = depth m ∧ e + 2*t < r := by
  have sub (i : ℕ × Fin r) (hi : i ∈ range (n+1) ×ˢ (univ : Finset (Fin r))) :
      i.1 ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hi).1)
  constructor
  · intro H
    have req := terminal_necessary hm le_rfl (fun i hi => (sub i hi).trans hn) H
    have eq : n = depth m := by
      obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) req)
      obtain ⟨ai,bi⟩ := mem_filter.mp hi
      exact le_antisymm hn (bi ▸ sub i ai)
    refine ⟨eq,lt_of_lt_of_le req ?_⟩
    have inc : ((range (n+1) ×ˢ (univ : Finset (Fin r))).filter
        fun i => i.1 = depth m) ⊆ {depth m} ×ˢ (univ : Finset (Fin r)) := by
      intro i hi
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2,mem_univ _⟩
    simpa using card_le_card inc
  · rintro ⟨rfl,hr⟩ p q hp hq H
    rw [copies_iff hr le_rfl (fun i _ => signal_nonneg m p i)
      (fun i _ => signal_nonneg m q i), clean_iff hm hp hq] at H
    exact (deletion_iff_key hm hp hq).mp H
end Discovery.Crystal
