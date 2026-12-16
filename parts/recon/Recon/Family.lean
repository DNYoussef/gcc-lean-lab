import Recon.Roots
noncomputable section
namespace Recon.A
open Finset
variable {X : Type*} [DecidableEq X] [Fintype X]

def table (n : ℕ) (x : ℝ) : ℕ :=
  if x = 1 then n-3 else if x = -1 then 1 else if x = 0 then 2 else 0

theorem catalog (i j : Root X) (ne : i ≠ j) :
    (gram i j = -2 ∨ gram i j = -1 ∨ gram i j = 0 ∨ gram i j = 1) ∧
    count gram i j = table (Fintype.card X) (gram i j) := by
  by_cases a : i.a = j.a
  · have b : i.b ≠ j.b := fun h => ne (Root.ext a h)
    rw [(pos i j).mpr (.inl ⟨a,b⟩),same_first i j a b]
    norm_num [table]
  by_cases b : i.b = j.b
  · rw [(pos i j).mpr (.inr ⟨b,a⟩),← reverse_count i j,same_first (rev i) (rev j) b a]
    norm_num [table]
  rw [cross i j a b]
  simp only [gram,if_neg a,if_neg b,eq_comm (a := i.b) (b := j.a)]
  split_ifs <;> norm_num [table]

theorem signed (n : 4 ≤ Fintype.card X) : Signed (gram (X := X)) 2 := by
  refine ⟨by norm_num,diag,sym,fun i j ne => (catalog i j ne).1,
    fun i => ⟨rev i,flip i⟩,?_,?_⟩
  · intro i j ne bad
    have c : 0 < count gram i j := by
      rw [(catalog i j ne).2]
      rcases (catalog i j ne).1 with e|e|e|e
      · exact (bad e).elim
      all_goals norm_num [table,e]; try omega
    obtain ⟨k,h⟩ := card_pos.mp c
    exact ⟨k,(mem_filter.mp h).2⟩
  · let f := (Fin.castLEEmb n).trans (Fintype.equivFin X).symm.toEmbedding
    let i : Root X := ⟨f 0,f 1,f.injective.ne (by decide)⟩
    let j : Root X := ⟨f 0,f 2,f.injective.ne (by decide)⟩
    exact ⟨i,j,(pos i j).mpr (.inl ⟨rfl,f.injective.ne (by decide : (1 : Fin 4) ≠ 2)⟩)⟩

def works (X : Type*) [DecidableEq X] [Fintype X] {T : Type*} (f : ℕ → T) :=
  complete (gram (X := X)) 2 (table (Fintype.card X)) (2*(Fintype.card X-2))
    (fun G i j => f (count G i j))

theorem criterion (n : 4 ≤ Fintype.card X) {T : Type*} (f : ℕ → T) :
    works X f ↔ f (Fintype.card X - 3) ≠ f 1 := by
  unfold works
  rw [recoding (signed n) (fun i j ne => (catalog i j ne).2) degree f]
  norm_num [table]

theorem obstruction_four (n : Fintype.card X = 4) {T : Type*} (f : ℕ → T) :
    ¬ works X f := by
  rw [criterion (show 4 ≤ Fintype.card X by omega) f,n]
  simp

theorem bit (n : 4 ≤ Fintype.card X) :
    works X (fun c => decide (c = 1)) ↔ 5 ≤ Fintype.card X := by
  rw [criterion n]
  simp
  <;> omega

theorem arithmetic (n : 4 ≤ Fintype.card X) (m : ℕ) :
    works X (fun c => c % m) ↔ ¬ m ∣ Fintype.card X - 4 := by
  rw [criterion n,ne_comm]
  have e : Fintype.card X - 4 = Fintype.card X - 3 - 1 := by omega
  rw [e]
  exact not_congr (Nat.modEq_iff_dvd' (by omega))

end Recon.A
