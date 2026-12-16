import Recon.Family
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I T : Type*} [Fintype I] [DecidableEq I]

/-- No regularity or four-level hypothesis in this identity. -/
def close (S : I → Finset I) (i : I) := insert i (S i)
def simple (S : I → Finset I) := (∀ i, i ∉ S i) ∧ (∀ i j, i ∈ S j ↔ j ∈ S i)

theorem jump {S : I → Finset I} (s : simple S) (i j : I) (ne : i ≠ j) :
    shared (close S) i j = shared S i j + if j ∈ S i then 2 else 0 := by
  let C := univ.filter fun k => i ∈ S k ∧ j ∈ S k
  by_cases e : j ∈ S i
  · have h := (s.2 i j).mpr e
    have eq : (univ.filter fun k => i ∈ close S k ∧ j ∈ close S k) = insert i (insert j C) := by
      ext k
      simp only [close,C,mem_filter,mem_insert,mem_univ,true_and]
      grind
    have a : j ∉ C := by simp [C,s.1 j]
    have b : i ∉ insert j C := by simp [C,s.1 i,ne]
    rw [shared,eq,card_insert_of_notMem b,card_insert_of_notMem a,if_pos e]
    rfl
  have h := mt (s.2 i j).mp e
  rw [if_neg e,add_zero]
  unfold shared
  congr 1
  ext k
  simp only [close,mem_filter,mem_insert,mem_univ,true_and]
  grind

def bit (n : ℕ) := decide (n % 4 < 2)
def pulse (S : I → Finset I) (i j : I) :=
  decide (bit (shared (close S) i j) ≠ bit (shared S i j))

theorem bit_recovery {S : I → Finset I} (s : simple S) (i j : I) (ne : i ≠ j) :
    pulse S i j = true ↔ j ∈ S i := by
  rw [pulse,jump s i j ne]
  by_cases e : j ∈ S i
  · simp only [e,ite_true,bit,decide_eq_true_eq,iff_true]
    generalize shared S i j = n
    by_cases a : n % 4 < 2 <;> simp [a,show (n + 2) % 4 < 2 ↔ ¬ n % 4 < 2 by omega]
  simp [e]

theorem all_graphs {S U : I → Finset I} (s : simple S) (u : simple U) :
    (∀ i j, i ≠ j → pulse S i j = pulse U i j) ↔ S = U := by
  refine ⟨fun same => ?_,by rintro rfl; simp⟩
  funext i
  ext j
  by_cases e : i = j
  · subst j; simp [s.1,u.1]
  rw [← bit_recovery s i j e,← bit_recovery u i j e,same i j e]

variable {G : Gram I} {d : ℝ} {r : ℕ} {v : ℝ → ℕ}
theorem simple_rows (g : Signed G d) : simple (rows G) := by
  have e : d ≠ 1 := g.big.ne'
  exact ⟨fun i => by simp [rows,g.diag,e],fun i j => by simp [rows,g.sym i j]⟩

theorem closed_rule (g : Signed G d) (tab : hasTable G v) (reg : regular G r) (f : ℕ → T) :
    complete G d v r (fun H i j => f (shared (close (rows H)) i j)) ↔
      f (v 1 + 2) ≠ f (v (-1)) := by
  have z := sensor g tab reg (fun H i j => f (shared (close (rows H)) i j))
    (fun x => f (v x + if x = 1 then 2 else 0)) (fun H h t _ i j ne => by
      dsimp only
      rw [jump (simple_rows h) i j ne,shared_count h,t i j ne];simp [rows])
  norm_num at z
  exact z

theorem one_of_two (g : Signed G d) (tab : hasTable G v) (reg : regular G r) :
    complete G d v r (fun H i j => bit (count H i j)) ∨
    complete G d v r (fun H i j => bit (shared (close (rows H)) i j)) := by
  rw [recoding g tab reg bit,closed_rule g tab reg bit]
  by_cases e : bit (v 1) = bit (v (-1))
  · right; rw [← e]
    generalize v 1 = n
    unfold bit
    by_cases a : n % 4 < 2 <;> simp [a,show (n + 2) % 4 < 2 ↔ ¬ n % 4 < 2 by omega]
  exact .inl e

theorem all_A {X : Type*} [Fintype X] [DecidableEq X] (n : 4 ≤ Fintype.card X) :
    complete (A.gram (X := X)) 2 (A.table (Fintype.card X)) (2*(Fintype.card X-2))
      (fun H i j => decide (shared (close (rows H)) i j = 1)) := by
  rw [closed_rule (A.signed n) (fun i j ne => (A.catalog i j ne).2) A.degree
    (fun c => decide (c = 1))]
  norm_num [A.table]
  omega

end Recon
