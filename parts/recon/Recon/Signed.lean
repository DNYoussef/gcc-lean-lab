import Mathlib

/-! Intrinsic reconstruction. Gram entries are scaled to ±1 on
the two signed relations. The diagonal magnitude may exceed 1. -/
noncomputable section
namespace Recon
variable {I T : Type*}
abbrev Gram (I : Type*) := I → I → ℝ
structure Signed (G : Gram I) (d : ℝ) : Prop where
  big : 1 < d
  diag : ∀ i, G i i = d
  sym : ∀ i j, G i j = G j i
  levels : ∀ i j, i ≠ j → G i j = -d ∨ G i j = -1 ∨ G i j = 0 ∨ G i j = 1
  flip : ∀ i, ∃ j, ∀ k, G j k = -G i k
  meet : ∀ i j, i ≠ j → G i j ≠ -d → ∃ k, G i k = 1 ∧ G j k = 1
  live : ∃ i j, G i j = 1

def agree (G H : Gram I) (f : ℝ → T) :=
  ∀ i j, i ≠ j → f (G i j) = f (H i j)
def identifies (G : Gram I) (d : ℝ) (f : ℝ → T) :=
  ∀ H, Signed H d → agree G H f → G = H

variable {G H : Gram I} {d : ℝ} (g : Signed G d) (h : Signed H d)
include g
theorem diagonal (i j : I) : G i j = d ↔ i = j := by
  have b := g.big
  constructor
  · intro e
    by_contra ne
    rcases g.levels i j ne with a|a|a|a <;> linarith
  · rintro rfl; exact g.diag _

theorem opposite (i j : I) : G i j = -d ↔ ∀ k, G j k = -G i k := by
  constructor
  · intro e
    obtain ⟨l,a⟩ := g.flip i
    have z : l = j := (diagonal g _ _).mp (by rw [a,e,neg_neg])
    exact z ▸ a
  · intro e
    rw [g.sym,e,g.diag]

def edge (G : Gram I) (d t : ℝ) (extra : Prop) (i j : I) :=
  G i j = t ∨ (G i j = -d ∧ extra)

theorem absent {t : ℝ} (ht : t = 1 ∨ t = -1) (extra : Prop) (i j : I) (ij : i ≠ j) :
    G i j = -d ↔ ¬ ∃ k, edge G d t extra i k ∧ edge G d t extra j k := by
  have b := g.big
  constructor
  · rintro e ⟨k,a,c⟩
    unfold edge at a c
    rw [(opposite g i j).mp e] at c
    rcases ht with rfl|rfl <;> rcases a with a|⟨a,_⟩ <;> rcases c with c|⟨c,_⟩ <;> linarith
  · intro no
    by_contra bad
    obtain ⟨k,a,c⟩ := g.meet i j ij bad
    apply no
    rcases ht with rfl|rfl
    · exact ⟨k,.inl a,.inl c⟩
    obtain ⟨l,e⟩ := g.flip k
    exact ⟨l,.inl (by rw [g.sym,e,g.sym k,a]),.inl (by rw [g.sym,e,g.sym k,c])⟩

theorem select (f : ℝ → T) (sep : f 1 ≠ f (-1)) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (nz : f 0 ≠ f t) (i j : I) :
    edge G d t (f (-d) = f t) i j ↔ i ≠ j ∧ f (G i j) = f t := by
  have b := g.big
  by_cases ij : i = j
  · subst j; rw [edge,g.diag]; rcases ht with rfl|rfl <;> simp [show d ≠ -d by linarith,
      show d ≠ 1 by linarith,show d ≠ -1 by linarith]
  rw [and_iff_right ij]
  have x : -d ≠ 1 := by linarith
  have y : -d ≠ -1 := by linarith
  have z : -d ≠ 0 := by linarith
  rcases g.levels i j ij with e|e|e|e <;> rw [edge,e] <;> rcases ht with rfl|rfl <;>
    norm_num [nz,sep,Ne.symm sep,x,y,z,Ne.symm x,Ne.symm y,Ne.symm z]

include h in
theorem restore (f : ℝ → T) (sep : f 1 ≠ f (-1)) (same : agree G H f) : G = H := by
  obtain ⟨t,ht,nz⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ f 0 ≠ f t := by
    by_cases a : f 0 = f 1
    · exact ⟨-1,.inr rfl,fun u => sep (a.symm.trans u)⟩
    exact ⟨1,.inl rfl,a⟩
  let ex := f (-d) = f t
  have edges (i j : I) : edge G d t ex i j ↔ edge H d t ex i j := by
    rw [select g f sep ht nz,select h f sep ht nz]
    by_cases a : i = j
    · simp [a]
    rw [same i j a]
  have b := g.big
  have anti (i j : I) : G i j = -d ↔ H i j = -d := by
    by_cases a : i = j
    · rw [a,g.diag,h.diag]
    rw [absent g ht ex i j a,absent h ht ex i j a]
    simp only [edges]
  have sign (i j : I) : G i j = t ↔ H i j = t := by
    by_cases a : G i j = -d
    · rw [a,(anti i j).mp a]
    simpa only [edge,iff_false_intro a,iff_false_intro (mt (anti i j).mpr a),false_and,or_false]
      using edges i j
  funext i j
  by_cases ij : i = j
  · rw [ij,g.diag,h.diag]
  obtain ⟨k,hk⟩ := g.flip i
  have l := (opposite h i k).mp ((anti i k).mp ((opposite g i k).mpr hk))
  have u := sign i j
  have v := sign k j
  rw [hk,l] at v
  have w := anti i j
  have d1 : Ne d (1) := by linarith
  have d2 : Ne d (-1) := by linarith
  have d0 : Ne d (0) := by linarith
  rcases g.levels i j ij with a|a|a|a <;> rcases h.levels i j ij with c|c|c|c <;>
    rcases ht with rfl|rfl <;> (try norm_num [a,c,d1,d2,d0] at u v w) <;>
    (try norm_num [a,c,d1,d2,d0]) <;> grind

def permute (G : Gram I) (σ : Equiv.Perm I) : Gram I := fun a b => G (σ a) (σ b)

theorem relabel (σ : Equiv.Perm I) : Signed (permute G σ) d := by
  refine ⟨g.big,fun i => g.diag _,fun i j => g.sym _ _,fun i j e => g.levels _ _ (σ.injective.ne e),?_,?_,?_⟩
  · intro i
    obtain ⟨j,e⟩ := g.flip (σ i)
    exact ⟨σ.symm j,fun k => by simp [permute,e]⟩
  · intro i j ne a
    obtain ⟨k,x,y⟩ := g.meet _ _ (σ.injective.ne ne) a
    exact ⟨σ.symm k,by simp [permute,x,y]⟩
  obtain ⟨i,j,e⟩ := g.live
  exact ⟨σ.symm i,σ.symm j,by simp [permute,e]⟩

theorem obstruction (f : ℝ → T) (loss : f 1 = f (-1)) :
    ∃ σ : Equiv.Perm I, agree G (permute G σ) f ∧ G ≠ permute G σ := by
  classical
  obtain ⟨i,k,ik⟩ := g.live
  obtain ⟨j,e⟩ := g.flip i
  have b := g.big
  have ki : k ≠ i := by intro a; rw [a,g.diag] at ik; linarith
  have kj : k ≠ j := by intro a; rw [a,(opposite g i j).mpr e] at ik; linarith
  let σ := Equiv.swap i j
  refine ⟨σ,?_,?_⟩
  · have signs (a : I) : (∀ x, G (σ a) x = G a x) ∨ (∀ x, G (σ a) x = -G a x) := by
      by_cases ai : a = i
      · subst a; right; intro x; simp [σ,e]
      by_cases aj : a = j
      · subst a; right; intro x; simp [σ,e]
      left; intro x; simp [σ,Equiv.swap_apply_of_ne_of_ne ai aj]
    intro a c ne
    have choices : permute G σ a c = G a c ∨ permute G σ a c = -G a c := by
      unfold permute
      rcases signs a with x|x <;> rcases signs c with y|y <;>
        rw [x,g.sym a,y,g.sym c] <;> simp
    rcases choices with z|z
    · rw [z]
    rw [z]
    rcases g.levels a c ne with u|u|u|u
    · have bad := (diagonal (relabel g σ) a c).mp (by rw [z,u,neg_neg])
      exact (ne bad).elim
    all_goals rw [u]; simp [loss]
  · intro eq
    have w := congrFun (congrFun eq i) k
    norm_num [permute,σ,Equiv.swap_apply_of_ne_of_ne ki kj,e,ik] at w

theorem classification (f : ℝ → T) : identifies G d f ↔ f 1 ≠ f (-1) := by
  refine ⟨fun ok loss => ?_,fun sep H h e => restore g h f sep e⟩
  obtain ⟨σ,s,bad⟩ := obstruction g f loss
  exact bad (ok _ (relabel g σ) s)

end Recon
