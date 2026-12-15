import Synergetics.ScalarLoss

/-!
# Three disjoint alternatives for a masked diagonal exit

For the wall with normal (1,1,-1), signed permutations fixing its normal
send (1,1,1) to each of (1,-1,-1) and (-1,1,-1). No step is positive
for two of these three alternatives. Consequently at most one third of
the words excluded by the first wall can have reached the common wall,
provided the common wall is over half a walk away. This argument uses
no probability estimate.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

def cap (F : Point → Int) (h : Int) : Window := fun p => F p ≤ 2*h

def otherK (p : Point) : Int := -K p
def otherL (p : Point) : Int := -L p

private def Good (F : Point → Int) : Prop :=
  F (0,0,0) = 0 ∧ (∀ p d, F (shift p d) = F p + F d) ∧
    (∀ d ∈ moves, F d % 2 = 0) ∧ (∀ n p, Reach n p → F p ≤ 2*(n:Int))

private theorem H_good : Good H :=
  ⟨rfl,by intros; simp only [H,shift]; omega,by decide,fun _ _ hp => (limits hp).1⟩

private theorem J_good : Good J :=
  ⟨rfl,by intros; simp only [J,shift]; omega,by decide,fun _ _ hp => (limits hp).2.1⟩

private theorem K_good : Good K :=
  ⟨rfl,by intros; simp only [K,shift]; omega,by decide,fun _ _ hp => (limits hp).2.2.1⟩

private theorem L_good : Good L :=
  ⟨rfl,by intros; simp only [L,shift]; omega,by decide,fun _ _ hp => (limits hp).2.2.2.1⟩

private theorem otherK_good : Good otherK :=
  ⟨by decide,by intros; simp only [otherK,K,shift]; omega,by decide,by
    intro n p hp; unfold Reach at hp; unfold otherK K; omega⟩

variable {n : Nat} {h j k : Int}

private theorem apart_cap {F G : Point → Int} (hf : Good F) (hg : Good G)
    (pair : ∀ d ∈ moves, F d + G d ≤ 2)
    (hn : (n : Int) ≤ h + k + 1) : Apart n (cap F h) (cap G k) := by
  induction n generalizing h k with
  | zero =>
    simp only [Apart,cap,hf.1,hg.1]
    omega
  | succ n ih =>
    rw [Apart]
    refine ⟨?_,?_,?_⟩
    · intro a p hp
      have u := hg.2.2.2 _ _ hp
      simp only [cap,hf.1] at a ⊢
      omega
    · intro a p hp
      have u := hf.2.2.2 _ _ hp
      simp only [cap,hg.1] at a ⊢
      omega
    · intro d hd
      have e (T : Point → Int) (ht : Good T) (i : Int) :
          pull d (cap T i) = cap T (i - T d / 2) := by
        have a := ht.2.2.1 d hd
        funext p; apply propext
        simp only [pull,cap,ht.2.1]
        omega
      rw [e F hf,e G hg]
      have u := pair d hd
      have v := hf.2.2.1 d hd
      have w := hg.2.2.1 d hd
      exact ih (by omega)

theorem JK_apart (hn : (n : Int) ≤ j + k + 1) : Apart n (cap J j) (cap K k) :=
  apart_cap J_good K_good (by decide) hn

private theorem multiplicity (hn : (n:Int) ≤ 2*h + 1) (W : Window) :
    dropCount n W (both (top h) (both (cap L h) (cap otherK h))) =
    dropCount n W (top h) + (dropCount n W (cap L h) + dropCount n W (cap otherK h)) := by
  have a : Apart n (top h) (cap L h) := apart_cap H_good L_good (by decide) (by omega)
  have b : Apart n (top h) (cap otherK h) := apart_cap H_good otherK_good (by decide) (by omega)
  have c : Apart n (cap L h) (cap otherK h) := apart_cap L_good otherK_good (by decide) (by omega)
  rw [(a.pair b).add,c.add]

theorem rename_stay {f : Point → Point}
    (hf : (moves.map f).Perm moves) (hz : f (0,0,0) = (0,0,0))
    (hs : ∀ p d, shift (f p) (f d) = f (shift p d))
    (n : Nat) (A B : Window) (e : ∀ p, A p ↔ B (f p)) :
    stay n A = stay n B := by
  induction n generalizing A B with
  | zero =>
    have a := e (0,0,0)
    rw [hz] at a
    by_cases t : A (0,0,0)
    · rw [stay_zero _ t,stay_zero _ (a.mp t)]
    · rw [stay_fail _ _ t,stay_fail _ _ (fun u => t (a.mpr u))]
  | succ n ih =>
    have a := e (0,0,0)
    rw [hz] at a
    by_cases t : A (0,0,0)
    · rw [stay_step _ _ t,stay_step _ _ (a.mp t),
        ← perm_sum (hf.map (fun d => stay n (pull d B))),List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      apply ih (pull x A) (pull (f x) B)
      intro p
      simp only [pull,e,hs]
    · rw [stay_fail _ _ t,stay_fail _ _ (fun u => t (a.mpr u))]

def loss (n : Nat) (h : Int) : Int := 12^n - (stay n (top h) : Int)

theorem H_loss (n : Nat) (h : Int) : dropCount n whole (top h) = loss n h :=
  drop_whole n (top h)

theorem J_loss (n : Nat) (h : Int) : dropCount n whole (cap J h) = loss n h := by
  have e : stay n (cap J h) = stay n (top h) := by
    apply rename_stay (f := fun p => (p.1,p.2.1,-p.2.2)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [cap,J,H,top]
    omega
  rw [drop_whole,e,loss]

theorem K_loss (n : Nat) (h : Int) : dropCount n whole (cap K h) = loss n h := by
  have e : stay n (cap K h) = stay n (top h) := by
    apply rename_stay (f := fun p => (p.1,-p.2.1,p.2.2)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [cap,K,H,top]
    omega
  rw [drop_whole,e,loss]

theorem L_loss (n : Nat) (h : Int) : dropCount n whole (cap L h) = loss n h := by
  have e : stay n (cap L h) = stay n (top h) := by
    apply rename_stay (f := fun p => (p.1,-p.2.1,-p.2.2)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [cap,L,H,top]
    omega
  rw [drop_whole,e,loss]

theorem otherL_loss (n : Nat) (h : Int) : dropCount n whole (cap otherL h) = loss n h := by
  have e : stay n (cap otherL h) = stay n (top h) := by
    apply rename_stay (f := fun p => (-p.1,p.2.1,p.2.2)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [cap,otherL,L,H,top]
    omega
  rw [drop_whole,e,loss]

private theorem otherK_loss (n : Nat) (h : Int) : dropCount n whole (cap otherK h) = loss n h := by
  have e : stay n (cap otherK h) = stay n (top h) := by
    apply rename_stay (f := fun p => (-p.1,p.2.1,-p.2.2)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [cap,otherK,K,H,top]
    omega
  rw [drop_whole,e,loss]

private theorem same_background (n : Nat) (h j : Int) :
    dropCount n (cap J j) (top h) = dropCount n (cap J j) (cap L h) ∧
    dropCount n (cap J j) (top h) = dropCount n (cap J j) (cap otherK h) := by
  unfold dropCount
  constructor
  · apply congrArg (Int.sub (stay n (cap J j)))
    apply congrArg Int.ofNat
    apply rename_stay (f := fun p => (p.1,-p.2.2,-p.2.1)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [both,cap,top,J,H,L]
    omega
  · apply congrArg (Int.sub (stay n (cap J j)))
    apply congrArg Int.ofNat
    apply rename_stay (f := fun p => (-p.2.2,p.2.1,-p.1)) (by decide)
      (by decide) (by intros; simp only [shift,Int.neg_add])
    intro p
    simp only [both,cap,top,J,H,otherK,K]
    omega

/-- With a common first face, at least two thirds of the words reaching a
second, adjacent diagonal face survive the first face. -/
theorem J_fraction (hn : (n:Int) ≤ 2*h+1) (j : Int) :
    2 * loss n j ≤ 3 * dropCount n (top h) (cap J j) := by
  let U := both (top h) (both (cap L h) (cap otherK h))
  have q := multiplicity hn whole
  rw [H_loss,L_loss,otherK_loss] at q
  change dropCount n whole U = _ at q
  have r := multiplicity hn (cap J j)
  rw [← (same_background n h j).1,← (same_background n h j).2] at r
  change dropCount n (cap J j) U = _ at r
  have s := drop_nonneg n U (cap J j)
  have j0 := J_loss n j
  have c (A B : Window) : both A B = both B A := by funext p; simp only [both,and_comm]
  rw [drop_whole,loss] at j0 q
  unfold dropCount at r s ⊢
  rw [c U] at s
  rw [c (top h),loss]
  omega

theorem K_fraction (hn : (n:Int) ≤ 2*h+1) (k : Int) :
    2 * loss n k ≤ 3 * dropCount n (top h) (cap K k) := by
  have e : stay n (both (top h) (cap J k)) = stay n (both (top h) (cap K k)) := by
    apply rename_stay (f := fun p => (p.1,p.2.2,p.2.1)) (by decide)
      (by decide) (by intros; rfl)
    intro p
    simp only [top,both,H,cap,J,K]
    omega
  have a := J_fraction hn k
  unfold dropCount at a ⊢
  rw [e] at a
  exact a

end
end Synergetics.FCC.History.Scalar
