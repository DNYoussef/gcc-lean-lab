import Synergetics.ScalarOrthogonal

/-!
# Bounds for a terminal walk count after fixing common diagonal faces

The upper estimates allow walks to touch the coordinate faces but rule out crossing them.
Lower bounds allow arbitrary coordinate walls.

At the integer part of three halves of m, compare the crystal
walk count with survival after imposing just the first one or
two diagonal walls. [Koutschan2013], Section 1.2, equation (1),
specifies the twelve steps. The estimates here count losses
when every prefix must stay inside the remaining walls.

The lower bounds `lower_J` and `lower_K` need the length to be
at most twice the first margin plus one. For the upper bounds
assume the largest starting coordinate plus the length is at
most twice m. Then the coordinate walls cause no further loss.
`upper_K` bounds the residual loss by twice a single-wall count.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

variable {m n : Nat} {a b c h j k : Int}

/-- Split the loss at two restrictions into the first loss and the extra loss after imposing it. -/
theorem chop (n : Nat) (W U V : Window) :
    dropCount n W (both U V) =
      dropCount n W U + dropCount n (both W U) V := by
  have eq : both W (both U V) = both (both W U) V := by
    funext p
    simp only [both,and_assoc]
  unfold dropCount
  rw [eq]
  omega

/-- Moving the diagonal wall farther away cannot increase the loss. -/
theorem loss_le (n : Nat) (le : h ≤ j) : loss n j ≤ loss n h := by
  rw [← H_loss,← H_loss]
  exact drop_antitone whole (fun p _ => by unfold top; omega)

/-- The single-wall loss is nonnegative. -/
theorem loss_nonneg (n : Nat) (h : Int) : 0 ≤ loss n h := by
  rw [← H_loss]
  exact drop_nonneg .. 

/-- Record the margin inequalities at the threshold when the coordinate walls cannot be crossed. -/
theorem shape_range (s : Shape m a b c h) (hn : n = depth m)
    (interior : a + n ≤ 2*(m:Int)) :
    (n : Int) ≤ 2*h+1 ∧ 2*(n : Int) ≤ 3*(h+c) ∧ h+b ≤ n := by
  simp only [Shape,depth] at *
  omega

/-- The crystal loses at least the words removed by its first diagonal face. -/
theorem lower_H (s : Shape m a b c h) (hn : n = depth m) :
    loss n h ≤ 12^n - (walks m n (a,b,c) : Int) := by
  rw [walk_box s (Nat.le_of_eq hn),← drop_whole,← H_loss]
  exact drop_antitone whole (fun _ _ x => x.1)

/-- After fixing H the remaining loss is at least two thirds of the unrestricted J loss. -/
theorem lower_J (s : Shape m a b c h) (hn : n = depth m) (far : (n:Int) ≤ 2*h+1) :
    2 * loss n (h+c) ≤ 3 * ((stay n (top h) : Int) - walks m n (a,b,c)) := by
  rw [walk_box s (Nat.le_of_eq hn)]
  -- Dropping all restrictions except H and J can only increase survival.
  have sub : stay n (box m a b c h) ≤ stay n (both (top h) (cap J (h+c))) :=
    stay_mono fun _ _ u => ⟨u.1,u.2.1⟩
  have z := J_fraction far (h+c)
  unfold dropCount at z
  omega

/-- After fixing H and J the remaining loss is at least two thirds of the unrestricted K loss. -/
theorem lower_K (s : Shape m a b c h) (hn : n = depth m) (far : (n:Int) ≤ 2*h+1) :
    2 * loss n (h+b) ≤ 3 * ((stay n (diag h (h+c)) : Int) - walks m n (a,b,c)) := by
  rw [walk_box s (Nat.le_of_eq hn)]
  have sub : stay n (box m a b c h) ≤ stay n (both (diag h (h+c)) (cap K (h+b))) :=
    stay_mono fun _ _ u => ⟨⟨u.1,u.2.1⟩,u.2.2.1⟩
  -- The J and K losses are disjoint in this range, even after fixing H.
  have apart : Apart n (cap J (h+c)) (cap K (h+b)) := by
    unfold Shape at s
    exact JK_apart (by omega)
  have s₁ := apart.add (top h)
  rw [chop] at s₁
  have e : both (top h) (cap J (h+c)) = diag h (h+c) := rfl
  rw [e] at s₁
  have z := K_fraction far (h+b)
  unfold dropCount at z s₁
  omega

/-- The last pair of opposite caps costs at most one K loss at the threshold. -/
theorem last_loss (s : Shape m a b c h) (hn : n = depth m) :
    dropCount n whole (both (cap L (h+b+c)) (cap otherL (h+a))) ≤ loss n (h+b) := by
  have d := drop_union n whole (cap L (h+b+c)) (cap otherL (h+a))
  rw [L_loss,otherL_loss] at d
  -- A wall whose margin covers every step contributes zero.
  have zero (r : Int) (hr : (n:Int) ≤ r) : loss n r = 0 := by
    have e : stay n (top r) = stay n whole := by
      apply stay_congr
      intro p hp
      have z := (limits hp).1
      exact ⟨fun _ => trivial,fun _ => by unfold top; omega⟩
    rw [loss,e,whole_stay,Int.natCast_pow]
    exact Int.sub_self _
  simp only [Shape,depth] at s hn
  -- At least one of the two last margins covers the full length.
  by_cases f : (n:Int) ≤ h+b+c
  · rw [zero _ f] at d
    have z := loss_le (h := h+b) (j := h+a) n (by omega)
    omega
  · rw [zero (h+a) (by omega)] at d
    have z := loss_le (h := h+b) (j := h+b+c) n (by omega)
    omega

/-- When no walk can cross a coordinate wall, the last two opposite
diagonal constraints cost at most one additional copy of the K loss. -/
theorem upper_K (s : Shape m a b c h) (hn : n = depth m)
    (interior : a + n ≤ 2*(m:Int)) :
    (stay n (diag h (h+c)) : Int) - walks m n (a,b,c) ≤ 2*loss n (h+b) := by
  let T := both (cap L (h+b+c)) (cap otherL (h+a))
  let U := both (cap K (h+b)) T
  -- On reachable displacements only the remaining diagonal caps matter.
  have e : walks m n (a,b,c) = stay n (both (diag h (h+c)) U) := by
    rw [walk_box s (Nat.le_of_eq hn)]
    apply stay_congr
    intro p hp
    have l := limits hp
    simp only [Shape,Limits,both,diag,box,U,T,cap,otherL] at s l ⊢
    omega
  rw [e]
  -- Bound the loss without the background and split off the K wall.
  have u := drop_mono U (n := n) (U := diag h (h+c)) (V := whole) (fun _ _ _ => trivial)
  have w := drop_union n whole (cap K (h+b)) T
  rw [K_loss] at w
  change dropCount n whole U ≤ loss n (h+b) + dropCount n whole T at w
  have t : dropCount n whole T ≤ loss n (h+b) := last_loss s hn
  change dropCount n (diag h (h+c)) U ≤ _
  omega

/-- With only H imposed, at most three J losses remain before reaching the full crystal count. -/
theorem upper_J (s : Shape m a b c h) (hn : n = depth m)
    (interior : a + n ≤ 2*(m:Int)) :
    (stay n (top h) : Int) - walks m n (a,b,c) ≤ 3*loss n (h+c) := by
  have u := drop_mono (cap J (h+c)) (n := n) (U := top h) (V := whole) (fun _ _ _ => trivial)
  rw [J_loss] at u
  change (stay n (top h) : Int) - stay n (diag h (h+c)) ≤ loss n (h+c) at u
  -- Add the one-wall J estimate to the bound after imposing both H and J.
  have t := upper_K s hn interior
  unfold Shape at s
  have q := loss_le (h := h+c) (j := h+b) n (by omega)
  omega

/-- Bound the total loss by one H loss and three J losses. -/
theorem upper_H (s : Shape m a b c h) (hn : n = depth m)
    (interior : a + n ≤ 2*(m:Int)) :
    12^n - (walks m n (a,b,c) : Int) ≤ loss n h + 3*loss n (h+c) := by
  have t := upper_J s hn interior
  unfold loss
  unfold loss at t
  omega

end
end Synergetics.FCC.History.Scalar
