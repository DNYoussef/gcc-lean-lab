import Bridge.Dual
import Bridge.Readout

/-! An equivalence of geometry and a family of entropy experiments. The
coordinates of the column totals carry labels. The rows may be anonymous. -/
noncomputable section
namespace Bridge.Equivalence
open Finset Real Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Bridge.Probes Bridge.Dual Bridge.Entropy

variable {I J : Type*} [Fintype J] [Fintype I] [DecidableEq I]

def feasible (S : J → Finset I) (w : J → I → ℝ) :=
  ∀ j, (∀ i ∈ S j, 0 ≤ w j i) ∧ (∑ i ∈ S j, w j i) = 1

def cols (S : J → Finset I) (w : J → I → ℝ) (i : I) :=
  ∑ j, if i ∈ S j then w j i else 0

def total (S : J → Finset I) (w : J → I → ℝ) :=
  ∑ j, ∑ i ∈ S j, eta (w j i)

/-- Hypograph at each feasible vector of column totals. The unobserved
entries outside the supports are ignored, equivalently extended by zero. -/
def profile (S : J → Finset I) : Set ((I → ℝ) × ℝ) :=
  {z | ∃ w, feasible S w ∧ cols S w = z.1 ∧ z.2 ≤ total S w}

def field (S : J → Finset I) (x : I → ℝ) := ∑ j, GK.Maslov.smoothMax 1 (S j) x

def eval (x : I → ℝ) (z : (I → ℝ) × ℝ) := z.2 + ∑ i, z.1 i*x i

theorem sum_rows (S : J → Finset I) (x : I → ℝ) (w : J → I → ℝ) :
    eval x (cols S w, total S w) = ∑ j, value (S j) x (w j) := by
  simp only [eval,cols,total,sum_mul]
  rw [sum_comm (f := fun i j => (if i ∈ S j then w j i else 0)*x i), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_add_distrib,value]
  exact sum_congr rfl fun i _ => by unfold eta; ring

/-- The data needed for this maximization are exactly the column totals
and the best feasible total row entropy at those totals. -/
theorem envelope (S : J → Finset I) (ne : ∀ j, (S j).Nonempty) (x : I → ℝ) :
    IsGreatest (eval x '' profile S) (field S x) := by
  constructor
  · have h (j : J) : ∃ w : I → ℝ, (∀ i ∈ S j, 0 ≤ w i) ∧ (∑ i ∈ S j, w i) = 1 ∧
        value (S j) x w = GK.Maslov.smoothMax 1 (S j) x := (maximum (ne j) x).1
    choose w hw m v using h
    refine ⟨(cols S w, total S w),⟨w,fun j => ⟨hw j,m j⟩,rfl,le_rfl⟩,?_⟩
    simp only [sum_rows,v,field]
  · rintro _ ⟨⟨c,y⟩,⟨w,ok,rfl,le⟩,rfl⟩
    calc
      _ ≤ eval x (cols S w,total S w) := add_le_add_left le _
      _ = _ := sum_rows S x w
      _ ≤ _ := sum_le_sum fun j _ =>
        (maximum (ne j) x).2 ⟨w j,(ok j).1,(ok j).2,rfl⟩

theorem field_of_profile (S T : J → Finset I) (sn : ∀ j, (S j).Nonempty)
    (tn : ∀ j, (T j).Nonempty) (he : profile S = profile T) (x : I → ℝ) :
    field S x = field T x := by
  have a := envelope S sn x
  rw [he] at a
  exact a.unique (envelope T tn x)

variable (P Q : I → Fin 8 → ℝ) (pu : ∀ i, q (P i) = 1) (qu : ∀ i, q (Q i) = 1)
    (ps : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2)
    (qs : ∀ i j, i ≠ j → Q i ⬝ᵥ Q j ≤ 1/2) (size : Fintype.card I = 240)

include pu qu ps qs size

theorem gram_of_panel {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (same : ∀ i j, i ≠ j →
      interaction (neighbors P) i j a b = interaction (neighbors Q) i j a b) :
    ∀ i j, P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
  intro i j
  by_cases pair : i = j
  · subst j
    exact (pu i).trans (qu i).symm
  have z := same i j pair
  rw [interaction_eq (neighbors P) (d := 56) (fun r => (optimal_distribution P pu ps size r).2.2.2) i j ha.le hb.le,
      interaction_eq (neighbors Q) (d := 56) (fun r => (optimal_distribution Q qu qs size r).2.2.2) i j ha.le hb.le,
      Geometry.shared_contact, Geometry.shared_contact] at z
  have pos := gap_pos (by norm_num : (0:ℝ) < (↑(56 : ℕ):ℝ)) ha hb
  have cnt : common P i j = common Q i j := Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ pos.ne' z)
  rcases table P pu ps size i j pair with h|h|h|h <;>
    rcases table Q qu qs size i j pair with k|k|k|k <;>
    first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at cnt; contradiction)

/-- Equality of the best feasible entropy profiles is equivalent to equality
of the entire labelled Gram matrix, across any two admissible configurations. -/
theorem profile_iff_gram :
    profile (neighbors P) = profile (neighbors Q) ↔
      ∀ i j, P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
  constructor
  · intro h
    have sn (i : I) : (neighbors P i).Nonempty := card_pos.mp (by
      have e : (neighbors P i).card = 56 := (optimal_distribution P pu ps size i).2.2.2
      omega)
    have tn (i : I) : (neighbors Q i).Nonempty := card_pos.mp (by
      have e : (neighbors Q i).card = 56 := (optimal_distribution Q qu qs size i).2.2.2
      omega)
    have m (i j : I) (a b : ℝ) :
        Probes.read (neighbors P) i j a b = Probes.read (neighbors Q) i j a b :=
      field_of_profile _ _ sn tn h (stimulus i j a b)
    apply gram_of_panel P Q pu qu ps qs size one_pos one_pos
    intro i j _
    simp only [interaction,m]
  · intro g
    have eq : neighbors P = neighbors Q := by
      funext i
      ext j
      simp [neighbors,g]
    rw [eq]

end Bridge.Equivalence
