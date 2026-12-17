import Recon.Counts

/-!
References. `Root X` models the roots e_a - e_b (a /= b) of the root system of
type A, and `gram` is their inner product (`realization`). For root systems
and finite reflection groups see J. E. Humphreys, "Reflection Groups and
Coxeter Groups", Cambridge University Press, 1990,
doi:10.1017/CBO9780511623646, Chapters 1 and 2 (chapter titles checked on
the publisher page 2026-12-16; text not read).
-/
noncomputable section
namespace Recon.A
open Finset
variable {X : Type*} [DecidableEq X]
@[ext] structure Root (X : Type*) where
  a : X
  b : X
  ne : a ≠ b
  deriving DecidableEq

def rev (i : Root X) : Root X := ⟨i.b,i.a,i.ne.symm⟩
def gram (i j : Root X) : ℝ :=
  (if i.a = j.a then 1 else 0) + (if i.b = j.b then 1 else 0) -
  (if i.a = j.b then 1 else 0) - (if i.b = j.a then 1 else 0)
def vector (i : Root X) (x : X) : ℝ :=
  (if i.a = x then 1 else 0) - (if i.b = x then 1 else 0)

theorem diag (i : Root X) : gram i i = 2 := by
  norm_num [gram,i.ne,i.ne.symm]
theorem sym (i j : Root X) : gram i j = gram j i := by
  unfold gram
  simp only [eq_comm (a := i.a),eq_comm (a := i.b)]
  ring
theorem flip (i j : Root X) : gram (rev i) j = -gram i j := by
  simp only [gram,rev]
  ring
theorem pos (i j : Root X) :
    gram i j = 1 ↔ (i.a = j.a ∧ i.b ≠ j.b) ∨ (i.b = j.b ∧ i.a ≠ j.a) := by
  have h := i.ne
  have k := j.ne
  unfold gram
  split_ifs <;> first | contradiction | norm_num <;> grind

variable [Fintype X]
instance : Fintype (Root X) := Fintype.ofEquiv {x : X × X // x.1 ≠ x.2}
  ⟨fun x => ⟨x.val.1,x.val.2,x.property⟩,fun x => ⟨(x.a,x.b),x.ne⟩,fun _ => rfl,fun _ => rfl⟩

theorem realization (i j : Root X) : vector i ⬝ᵥ vector j = gram i j := by
  simp only [dotProduct,vector,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    mem_univ,ite_true,gram]
  simp only [eq_comm (a := j.a),eq_comm (a := j.b)]
  ring

theorem line (a : X) (s : Finset X) (miss : a ∉ s) :
    (univ.filter fun k : Root X => a = k.a ∧ k.b ∈ s).card = s.card := by
  apply card_bij (fun k _ => k.b)
  · intro k h; exact (mem_filter.mp h).2.2
  · intro k u l v e
    exact Root.ext ((mem_filter.mp u).2.1.symm.trans (mem_filter.mp v).2.1) e
  · intro b hb
    have ne : a ≠ b := fun h => miss (h.symm ▸ hb)
    exact ⟨⟨a,b,ne⟩,mem_filter.mpr ⟨mem_univ _,rfl,hb⟩,rfl⟩

theorem reverse_card (p : Root X → Prop) [DecidablePred p] :
    (univ.filter fun k => p (rev k)).card = (univ.filter p).card := by
  apply card_bij (fun k _ => rev k)
  · intro k h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro i _ j _ e; exact congrArg rev e
  · intro k h; exact ⟨rev k,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩

theorem degree (i : Root X) : (rows gram i).card = 2*(Fintype.card X-2) := by
  let s := (univ.erase i.a).erase i.b
  have sz : s.card = Fintype.card X - 2 := by
    simp [s,card_erase_eq_ite,i.ne.symm]; omega
  have h := line i.a s (by simp [s])
  have l := line i.b s (by simp [s])
  rw [← reverse_card] at l
  let u := univ.filter fun k : Root X => i.a = k.a ∧ k.b ∈ s
  let v := univ.filter fun k : Root X => i.b = k.b ∧ k.a ∈ s
  have dis : Disjoint u v := by
    rw [disjoint_left]
    intro k a b
    have c := (mem_filter.mp a).2.2
    rw [← (mem_filter.mp b).2.1] at c
    simp [s] at c
  have eq : rows gram i = u ∪ v := by
    ext k
    have a := k.ne
    simp [rows,pos,u,v,s]
    <;> grind
  rw [eq,card_union_of_disjoint dis, two_mul]
  exact congrArg₂ (· + ·) (h.trans sz) (l.trans sz)

theorem same_first (i j : Root X) (a : i.a = j.a) (b : i.b ≠ j.b) :
    count gram i j = Fintype.card X - 3 := by
  let s := ((univ.erase i.a).erase i.b).erase j.b
  have z : j.b ≠ i.a := a.symm ▸ j.ne.symm
  have sz : s.card = Fintype.card X - 3 := by
    simp [s,card_erase_eq_ite,i.ne.symm,z,b.symm]; omega
  refine Eq.trans ?_ ((line i.a s (by simp [s])).trans sz)
  unfold count
  congr 1
  ext k
  have e := k.ne
  simp [pos,s]
  <;> grind

theorem reverse_count (i j : Root X) : count gram (rev i) (rev j) = count gram i j := by
  unfold count
  rw [← reverse_card (fun k => gram (rev i) k = 1 ∧ gram (rev j) k = 1)]
  have e (x y : Root X) : gram (rev x) (rev y) = gram x y := by
    rw [flip,sym x,flip,sym y,neg_neg]
  simp only [e]

def slot (a b : X) : Finset (Root X) := if h : a ≠ b then {⟨a,b,h⟩} else ∅
theorem slot_mem (i : Root X) (a b : X) : i ∈ slot a b ↔ i.a = a ∧ i.b = b := by
  have z := i.ne
  unfold slot
  split
  · simp [Root.ext_iff]
  · simp; grind

theorem cross (i j : Root X) (a : i.a ≠ j.a) (b : i.b ≠ j.b) :
    count gram i j = (if i.a = j.b then 0 else 1) + (if j.a = i.b then 0 else 1) := by
  have dis : Disjoint (slot i.a j.b) (slot j.a i.b) := by
    simp only [disjoint_left,slot_mem]
    grind
  have eq : (univ.filter fun k => gram i k = 1 ∧ gram j k = 1) = slot i.a j.b ∪ slot j.a i.b := by
    ext k; simp only [mem_filter,mem_univ,true_and,pos,mem_union,slot_mem]; grind
  rw [count,eq,card_union_of_disjoint dis]
  have sc (u v : X) : (slot u v).card = if u = v then 0 else 1 := by
    by_cases e : u = v <;> simp [slot,e]
  rw [sc,sc]

end Recon.A
