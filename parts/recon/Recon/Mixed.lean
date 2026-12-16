import Recon.Repair

/-! Sensors that can split the zero-inner-product class. -/
noncomputable section
namespace Recon.Mixed
open Finset
variable {I T : Type*} [Fintype I] {G H : Gram I} {d : ℝ}

def label (f : ℕ → T) (G : Gram I) (i j : I) := f (count G i j)
def same (f : ℕ → T) (G H : Gram I) :=
  ∀ i j, i ≠ j → label f G i j = label f H i j

/-- The two signed readings are fixed. Orthogonal readings can vary
from pair to pair but are invariant on replacing one endpoint by its opposite. -/
structure Stable (G : Gram I) (d : ℝ) (f : ℕ → T) (p m : T) : Prop where
  pos : ∀ i j, G i j = 1 → label f G i j = p
  neg : ∀ i j, G i j = -1 → label f G i j = m
  zero : ∀ i j k, G i j = 0 → G i k = -d → label f G i j = label f G k j

variable {f : ℕ → T} {p m : T}
theorem lsym (f : ℕ → T) (G : Gram I) (i j : I) : label f G i j = label f G j i := by
  simp only [label,count,and_comm]

theorem recover (g : Signed G d) (h : Signed H d) (a : Stable G d f p m)
    (b : Stable H d f p m) (sep : p ≠ m) (eq : same f G H)
    (anti : ∀ i j, G i j = -d ↔ H i j = -d) : G = H := by
  have pos (A : Gram I) (u : Signed A d) (s : Stable A d f p m)
      (i j k : I) (ne : i ≠ j) (nk : A i j ≠ -d) (ik : A i k = -d) :
      A i j = 1 ↔ label f A i j = p ∧ label f A k j = m := by
    have e := (opposite u i k).mp ik j
    rcases u.levels i j ne with t|t|t|t
    · exact (nk t).elim
    · rw [s.neg i j t];norm_num [t,Ne.symm sep]
    · rw [s.zero i j k t ik,t]
      exact iff_of_false (by norm_num) (fun z => sep (z.1.symm.trans z.2))
    exact iff_of_true t ⟨s.pos i j t,s.neg k j (by rw [e,t])⟩
  have plus (i j : I) : G i j = 1 ↔ H i j = 1 := by
    by_cases ne : i = j
    · rw [ne,g.diag,h.diag]
    by_cases nk : G i j = -d
    · rw [nk,(anti i j).mp nk]
    obtain ⟨k,z⟩ := g.flip i
    have ik := (opposite g i k).mpr z
    have kj : k ≠ j := by rintro rfl; contradiction
    rw [pos G g a i j k ne nk ik,pos H h b i j k ne (mt (anti i j).mpr nk) ((anti i k).mp ik),
      eq i j ne,eq k j kj]
  apply restore g h (fun x => x = 1) (by norm_num)
  exact fun i j _ => propext (plus i j)

theorem unique_antipodes (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m) :
    (∀ H, Signed H d → Stable H d f p m → same f G H → G = H) ↔
    (∀ H, Signed H d → Stable H d f p m → same f G H →
      ∀ i j, G i j = -d ↔ H i j = -d) := by
  constructor
  · intro ok H h b e; rw [ok H h b e];simp
  · exact fun ok H h b e => recover g h a b sep e (ok H h b e)

theorem perm_stable (a : Stable G d f p m) (σ : Equiv.Perm I) :
    Stable (permute G σ) d f p m := by
  have e (i j : I) : label f (permute G σ) i j = label f G (σ i) (σ j) := by
    rw [label,perm_count];rfl
  exact ⟨fun i j t => (e i j).trans (a.pos _ _ t),
    fun i j t => (e i j).trans (a.neg _ _ t),
    fun i j k t u => (e i j).trans ((a.zero _ _ _ t u).trans (e k j).symm)⟩

theorem swap (g : Signed G d) (a : Stable G d f p m) (loss : p = m) :
    ∃ σ : Equiv.Perm I, same f G (permute G σ) ∧ G ≠ permute G σ := by
  classical
  obtain ⟨i,k,ik⟩ := g.live
  obtain ⟨j,e⟩ := g.flip i
  have ij := (opposite g i j).mpr e
  have b := g.big
  have ki : k ≠ i := by intro z; rw [z,g.diag] at ik;linarith
  have kj : k ≠ j := by intro z; rw [z,ij] at ik;linarith
  have change (l : I) (li : l ≠ i) (lj : l ≠ j) : label f G i l = label f G j l := by
    rcases g.levels i l li.symm with t|t|t|t
    · exact (lj ((diagonal g l j).mp (by rw [g.sym,e,t,neg_neg]))).elim
    · rw [a.neg i l t,a.pos j l (by rw [e,t];norm_num),loss]
    · exact a.zero i l j t ij
    rw [a.pos i l t,a.neg j l (by rw [e,t]),loss]
  let σ := Equiv.swap i j
  refine ⟨σ,?_,?_⟩
  · intro x y ne
    have z : label f (permute G σ) x y = label f G (σ x) (σ y) := by rw [label,perm_count];rfl
    rw [z]
    have c (l : I) (li : l ≠ i) (lj : l ≠ j) : label f G l i = label f G l j :=
      (lsym _ _ _ _).trans ((change l li lj).trans (lsym _ _ _ _))
    have w := lsym f G i j
    have diff : i ≠ j := by intro u; rw [u,g.diag] at ij;linarith
    simp only [σ,Equiv.swap_apply_def]
    split_ifs <;> grind
  · intro eq
    have w := congrFun (congrFun eq i) k
    norm_num [permute,σ,Equiv.swap_apply_of_ne_of_ne ki kj,e,ik] at w

theorem criterion (g : Signed G d) (a : Stable G d f p m) :
    (∀ H, Signed H d → Stable H d f p m → same f G H → G = H) ↔
    p ≠ m ∧ (∀ H, Signed H d → Stable H d f p m → same f G H →
      ∀ i j, G i j = -d ↔ H i j = -d) := by
  constructor
  · intro ok
    have sep : p ≠ m := by
      intro loss
      obtain ⟨σ,s,bad⟩ := swap g a loss
      exact bad (ok _ (relabel g σ) (perm_stable a σ) s)
    exact ⟨sep,(unique_antipodes g a sep).mp ok⟩
  exact fun e => (unique_antipodes g a e.1).mpr e.2

end Recon.Mixed
