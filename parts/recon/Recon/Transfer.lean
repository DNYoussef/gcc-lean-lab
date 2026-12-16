import Recon.Repair
import Bridge.Carrier
noncomputable section
namespace Recon
open Finset Bridge.Probes Bridge.Equivalence Bridge.Arithmetic
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S U : I → Finset I} {r : ℕ}

def contrast (S : I → Finset I) (r : ℕ) (q : ℝ) (i j : I) :=
  interaction (close S) i j (((r:ℝ)+1)*q) (((r:ℝ)+1)*(q^2-1)) -
  interaction S i j (r*q) (r*(q^2-1))

theorem close_regular (s : simple S) (a : ∀ i, (S i).card = r) (i : I) :
    (close S i).card = r+1 := by rw [close,card_insert_of_notMem (s.1 i),a]

theorem contrast_formula (s : simple S) (a : ∀ i, (S i).card = r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) (ne : i ≠ j) :
    contrast S r q i j = if j ∈ S i then 2 * Real.log q else 0 := by
  have h := programmed (close S) (Nat.succ_pos r) (close_regular s a) i j hq
  rw [Nat.cast_succ] at h
  rw [contrast,h,programmed S hr a i j hq,jump s i j ne]
  split_ifs <;> push_cast <;> ring

theorem robust (s : simple S) (a : ∀ i, (S i).card = r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) (ne : i ≠ j) {y : ℝ}
    (err : |y - contrast S r q i j| < Real.log q) : Real.log q < y ↔ j ∈ S i := by
  rw [contrast_formula s a hr hq i j ne,abs_lt] at err
  split_ifs at err with e
  · exact iff_of_true (by linarith) e
  exact iff_of_false (by linarith) e

theorem profile_counts (a : ∀ i, (S i).card = r) (b : ∀ i, (U i).card = r) (hr : 0 < r)
    (e : profile S = profile U) (i j : I) : shared S i j = shared U i j := by
  have p : ∀ i, (S i).Nonempty := fun i => card_pos.mp (by rw [a]; exact hr)
  have t : ∀ i, (U i).Nonempty := fun i => card_pos.mp (by rw [b]; exact hr)
  have z (x y : ℝ) : Bridge.Probes.read S i j x y = Bridge.Probes.read U i j x y :=
    field_of_profile _ _ p t e (stimulus i j x y)
  have eq : interaction S i j 1 1 = interaction U i j 1 1 := by simp only [interaction,z]
  rw [interaction_eq S a i j zero_le_one zero_le_one,interaction_eq U b i j zero_le_one zero_le_one] at eq
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀
    (gap_pos (Nat.cast_pos.mpr hr) one_pos one_pos).ne' eq)

theorem entropy_pair (s : simple S) (u : simple U)
    (a : ∀ i, (S i).card = r) (b : ∀ i, (U i).card = r) (hr : 0 < r) :
    (profile S = profile U ∧ profile (close S) = profile (close U)) ↔ S = U := by
  refine ⟨fun e => (all_graphs s u).mp ?_,by rintro rfl; simp⟩
  intro i j _
  rw [pulse,pulse,profile_counts a b hr e.1,
    profile_counts (close_regular s a) (close_regular u b) (Nat.succ_pos r) e.2]

/-- Two lists of inputs depend only on labels and degree.
Both exact scalar outputs together identify every labelled graph of that degree. -/
theorem two_integers (hr : 0 < r) :
    ∃ z w : I → ℕ, (∀ i, 0 < z i ∧ 0 < w i) ∧
    ∀ S U : I → Finset I, simple S → simple U →
    (∀ i, (S i).card = r) → (∀ i, (U i).card = r) →
    ((output S z = output U z ∧ output (close S) w = output (close U) w) ↔ S = U) := by
  obtain ⟨p,inj,pr⟩ := Bridge.Carrier.assign (I × I) (r+2)
  have pp := fun i => (pr i).1
  have odd : ∀ i, 2 < p i := fun i => by have h := (pr i).2; omega
  obtain ⟨z,zp,za⟩ := pack (J := I) hr Prod.fst Prod.snd p pp odd
    (fun i => by have h := (pr i).2; omega) inj
  obtain ⟨w,wp,wa⟩ := pack (J := I) (Nat.succ_pos r) Prod.fst Prod.snd p pp odd
    (fun i => by have h := (pr i).2; omega) inj
  refine ⟨z,w,fun i => ⟨(zp i).1,(wp i).1⟩,?_⟩
  intro S U s u a b
  refine ⟨fun e => (all_graphs s u).mp ?_,by rintro rfl; simp⟩
  intro i j _
  have l : shared S i j = shared U i j :=
    (za S a (i,j)).symm.trans (e.1.symm ▸ za U b (i,j) : padicValNat (p (i,j)) (output S z) = _)
  have k : shared (close S) i j = shared (close U) i j :=
    (wa _ (close_regular s a) (i,j)).symm.trans ((congrArg (padicValNat (p (i,j))) e.2).trans
      (wa _ (close_regular u b) (i,j)))
  rw [pulse,pulse,l,k]

end Recon
