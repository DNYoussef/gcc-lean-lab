import Recon.Repair

/-!
References. `reflected` asks that the family be closed under the reflections
j -> j - <i, j> i, as roots of squared length 2 are in a simply laced root
system (see Humphreys, cited in Recon/Roots.lean). We did not search the
literature for `singleton`; the plan notes it as likely known.
-/
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I : Type*} [Fintype I] [DecidableEq I] {G H : Gram I}
def reflected (G : Gram I) := ∀ i j, ∃ k, ∀ l, G k l = G j l - G i j * G i l
theorem singleton (g : Signed G 2) (r : reflected G) (i j : I) (ne : i ≠ j) :
    shared (close (rows G)) i j = 1 ↔ G i j = -1 := by
  rw [jump (simple_rows g) i j ne,shared_count g]
  by_cases e : G i j = 1
  · rw [if_pos (by simp [rows,e] : j ∈ rows G i),e]; norm_num; omega
  rw [if_neg (by simp [rows,e] : j ∉ rows G i),add_zero,count,card_eq_one]
  constructor
  · rintro ⟨k,h⟩
    have f (l : I) : G i l = 1 ∧ G j l = 1 ↔ l = k := by
      have z := Finset.ext_iff.mp h l
      simpa using z
    obtain ⟨a,b⟩ := (f k).mpr rfl
    rcases g.levels i j ne with t|t|t|t
    · rw [(opposite g i j).mp t,a] at b; norm_num at b
    · exact t
    · obtain ⟨l,u⟩ := r i k
      obtain ⟨m,v⟩ := r j l
      obtain ⟨w,z⟩ := g.flip m
      have q : G j l = 1 := by rw [g.sym,u,a,t,g.sym k,b];norm_num
      have wk : w = k := (f w).mp (by
        constructor
        · rw [g.sym,z,v,q,u,a,g.sym j i,t,g.diag,g.sym k,a];norm_num
        · rw [g.sym,z,v,q,u,a,t,g.diag,g.sym k,b];norm_num)
      have y := z k
      rw [wk,v,q,u,a,b,g.diag] at y
      norm_num at y
    · contradiction
  · intro t
    obtain ⟨k,z⟩ := r i j
    refine ⟨k,?_⟩
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      exact ((diagonal g k l).mp (by rw [z,a,b,t];norm_num)).symm
    · rintro rfl
      constructor
      · rw [g.sym,z,g.diag,g.sym j i,t]; norm_num
      · rw [g.sym,z,g.diag,t];norm_num

theorem reflected_restore (g : Signed G 2) (h : Signed H 2) (r : reflected G) (s : reflected H)
    (same : ∀ i j, i ≠ j → (shared (close (rows G)) i j = 1 ↔
        shared (close (rows H)) i j = 1)) : G = H := by
  apply restore g h (fun t => t = -1) (by norm_num)
  intro i j ne
  exact propext (((singleton g r i j ne).symm.trans (same i j ne)).trans (singleton h s i j ne))
end Recon
