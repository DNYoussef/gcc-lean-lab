import Synergetics.BoxLocal
import Synergetics.BoxTwist
import Synergetics.TwistSites
import Synergetics.DoubleRenewal
import Synergetics.RationalTrig

/-!
# When equal lengths and equal individual histories are insufficient

The two vacancy choices differ by opposite quarter turns about the
longitudinal axis. They have the same endpoint keys and even the
same Gram matrix over the rationals. Through the stated time the
connecting walks cannot feel the octahedral cut of the box.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC Synergetics.RationalTrig

variable {m a s n : ℕ}

def Valid (m a s : ℕ) : Prop := 7 ≤ m ∧ (a = 2 ∨ a = 3) ∧ 2*s+a=m+1

theorem sites (e : Valid m a s) :
    Inside m (start m a) ∧ Inside m (target m a) ∧ Inside m (other m a) ∧
    start m a ≠ target m a ∧ start m a ≠ other m a := by
  simp only [Valid,start,target,other,Inside,peak,mass,Nat.max_le,ne_eq,Prod.mk.injEq] at *
  omega

theorem same_key (m a : ℕ) : key (target m a) = key (other m a) := by
  simp only [key,target,other,peak,low,mass,Int.natAbs_neg]

/-- The embedding here uses unscaled lattice coordinates. -/
def vec (p : FCC.Point) : Fin 3 → ℚ := ![(p.1:ℚ),(p.2.1:ℚ),(p.2.2:ℚ)]

theorem same_gram (m a : ℕ) :
    q (vec (target m a)) = q (vec (other m a)) ∧
    vec (start m a) ⬝ᵥ vec (target m a) = vec (start m a) ⬝ᵥ vec (other m a) := by
  norm_num [vec,q,dotProduct,Fin.sum_univ_three,start,target,other,Matrix.cons_val_two]

theorem same_metric (m a : ℕ) :
    quadrance (vec (start m a)) (vec (target m a)) =
      quadrance (vec (start m a)) (vec (other m a)) ∧
    spread (vec (start m a)) (vec (target m a)) =
      spread (vec (start m a)) (vec (other m a)) := by
  obtain ⟨l,d⟩ := same_gram m a
  constructor
  · rw [quadrance,quadrance,q_sub,q_sub,dotProduct_comm _ (vec (start m a)),
      dotProduct_comm (vec (other m a)) (vec (start m a)),l,d]
  · rw [spread,spread,gram,gram,l,d]

theorem box_identical (m a t : ℕ) :
    boxHit m (target m a) t (start m a) = boxHit m (other m a) t (start m a) := by
  simpa only [start,target,other] using box_twist m t (2*m) (-2*(m:ℤ)+2) a 1

/-- The exact time when the first octahedral face can interfere. -/
def first (m : ℕ) : ℕ := (9*m-5)/2

theorem first_eq (e : Valid m a s) : first m = 4*m-2+s := by
  unfold first
  unfold Valid at e
  omega

theorem hits_before (e : Valid m a s) (hn : n < first m) :
    (crystal m).hit (target m a) n (start m a) =
    (crystal m).hit (other m a) n (start m a) := by
  obtain ⟨hp,hq,hr,_⟩ := sites e
  rw [first_eq e] at hn
  have l (w : FCC.Point) (hw : w = target m a ∨ w = other m a) :
      (crystal m).hit w n (start m a) = boxHit m w n (start m a) := by
    apply hit_eq_box_caps hp
    all_goals
      rcases hw with rfl | rfl <;> simp only [start,target,other,Valid] at * <;> omega
  rw [l _ (.inl rfl),l _ (.inr rfl),box_identical]

theorem deleted_before (e : Valid m a s) (hn : n < first m) :
    deletedPair m (start m a) (target m a) n =
    deletedPair m (start m a) (other m a) n := by
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites e
  apply (pair_history_iff_hit hp hq hp hr hpq hpr rfl (same_key m a) n).mpr _ n le_rfl
  exact fun i hi => hits_before e (lt_of_le_of_lt hi hn)

end Synergetics.Vacancy.Twist
