import Synergetics.ScalarMode
import Synergetics.ScalarInterior
import Synergetics.ScalarTail

/-!
# Exits across a coordinate wall

A letter changes the first coordinate by −1, 0, 1 with multiplicities
4, 4, 4. Giving a factor of 28 for each unit of required progress
gives an integral bound on the number of words that cross beyond a square face.
At nonnegative margin s an exit needs at least s + 1 units of progress.

Each of the twelve FCC steps contributes one, zero or minus one
to a chosen coordinate. The four choices that increase it receive
weight 28 in an upper bound for exits. The other eight need only
weight one, so the total per step is 120. Compare the step set
in [Koutschan2013], Section 1.2, and the exponential bound in
[Hoeffding1963], equations (1.7)-(1.8).

For nonnegative margin, `side_bound` uses induction on the word
length, allowing the margin to vary. At the site threshold,
`side_small_shape` compares this estimate with a binomial lower
bound on diagonal losses. It proves the strict factor 28 for a
length of at least 300 when the largest coordinate is at most
two fifths of the length, that coordinate plus the length exceeds
twice the scale and the diagonal margin is in the stated range.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164

[Hoeffding1963] Wassily Hoeffding.
Probability Inequalities for Sums of Bounded Random Variables.
Journal of the American Statistical Association 58(301), 13-30, 1963.
doi:10.1080/01621459.1963.10500830
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

/-- Keep the lattice points where the specified coordinate form is at most the given level. -/
def axis (T : Point → ℤ) (s : ℤ) : Window := fun p => T p ≤ s

/-- Count words that fail the upper bound on the first coordinate. -/
def side (n : ℕ) (s : ℤ) := (12:ℤ)^n - stay n (axis X s)

/-- Group the first letters by the three possible changes to that coordinate. -/
private theorem side_rec (n : ℕ) (s : ℤ) (hs : 0 ≤ s) :
    side (n+1) s = 4*side n (s-1) + 4*side n s + 4*side n (s+1) := by
  -- For a given first step pull the coordinate test back by its displacement.
  have e (d : Point) :
      stay n (pull d (axis X s)) = stay n (axis X (s-X d)) := by
    apply stay_congr
    intro p _
    simp only [pull,axis,X,shift]
    omega
  unfold side
  rw [stay_step _ _ (by simp only [axis,X]; omega),pow_succ]
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e,X,Int.sub_zero,
    show ∀ a : ℤ, a - -1 = a+1 from fun _ => by omega]
  omega

/-- Moving the wall outward can only reduce the loss. -/
theorem side_mono {s t : ℤ} (n : ℕ) (le : s ≤ t) : side n t ≤ side n s := by
  have u : stay n (axis X s) ≤ stay n (axis X t) :=
    stay_mono fun _ _ h => le_trans h le
  unfold side
  omega

/-- Each required unit of progress costs a factor of 28 against growth by 120 per step. -/
theorem side_bound (n : ℕ) (s : ℤ) :
    side n s * 28^(s+1).toNat ≤ 120^n := by
  by_cases hs : 0 ≤ s
  · induction n generalizing s with
    | zero =>
      rw [side,stay_zero _ (by simp only [axis,X]; omega)]
      simp
    | succ n ih =>
      -- A positive step consumes one unit of margin. At zero the new margin already excludes the
      -- start.
      have a : side n (s-1) * 28^s.toNat ≤ 120^n := by
        by_cases hz : 0 < s
        · simpa only [sub_add_cancel] using ih (s-1) (by omega)
        · rw [show s.toNat = 0 by omega,pow_zero,mul_one]
          exact le_trans (sub_le_self _ (by positivity : 0 ≤ (stay n (axis X (s-1)):ℤ)))
            (pow_le_pow_left₀ (by decide) (by decide) _)
      have b := ih s hs
      -- The terms with unchanged or increased margin share the same upper estimate.
      have d := side_mono (s := s) (t := s+1) n (by omega)
      rw [side_rec n s hs]
      have e := mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ (28:ℤ)^(s+1).toNat)
      rw [show (s+1).toNat = s.toNat + 1 by omega,pow_succ] at b e ⊢
      rw [pow_succ _ n]
      linarith only [a,b,e]
  · rw [show (s+1).toNat = 0 by omega,pow_zero,mul_one]
    exact le_trans (sub_le_self _ (by positivity : 0 ≤ (stay n (axis X s):ℤ)))
      (pow_le_pow_left₀ (by decide) (by decide) _)


/-- Swapping coordinates gives the same loss at the second coordinate wall. -/
private theorem axis_Y (n : ℕ) (s : ℤ) : dropCount n whole (axis Y s) = side n s := by
  rw [drop_whole,side]
  exact congrArg (fun a : ℕ => (12:ℤ)^n - a)
    (rename_stay (f := fun p => (p.2.1,p.1,p.2.2))
      (by decide) rfl (by intros; rfl) n (axis Y s) (axis X s) (fun _ => Iff.rfl))

/-- The third coordinate wall gives the same single-wall loss as well. -/
private theorem axis_Z (n : ℕ) (s : ℤ) : dropCount n whole (axis Z s) = side n s := by
  rw [drop_whole,side]
  exact congrArg (fun a : ℕ => (12:ℤ)^n - a)
    (rename_stay (f := fun p => (p.2.2,p.2.1,p.1))
      (by decide) rfl (by intros; rfl) n (axis Z s) (axis X s) (fun _ => Iff.rfl))

variable {m n : ℕ} {a b c h : ℤ}

/-- Intersect the three upper coordinate tests after translating the start to the origin. -/
def coords (m : ℕ) (a b c : ℤ) : Window :=
  both (axis X (2*(m:ℤ)-a)) (both (axis Y (2*(m:ℤ)-b)) (axis Z (2*(m:ℤ)-c)))

/-- Bound the combined loss by three copies of the loss at the nearest coordinate wall. -/
theorem coords_bound (s : Shape m a b c h) (n : ℕ) :
    dropCount n whole (coords m a b c) ≤ 3 * side n (2*(m:ℤ)-a) := by
  unfold Shape at s
  unfold coords
  refine le_trans (drop_union ..) ?_
  have e : dropCount n whole (axis X (2*(m:ℤ)-a)) = side n (2*(m:ℤ)-a) := drop_whole .. 
  have t := drop_union n whole (axis Y (2*(m:ℤ)-b)) (axis Z (2*(m:ℤ)-c))
  rw [axis_Y,axis_Z] at t
  have u := side_mono n (show 2*(m:ℤ)-a ≤ 2*(m:ℤ)-b by omega)
  have v := side_mono n (show 2*(m:ℤ)-a ≤ 2*(m:ℤ)-c by omega)
  omega

/-- Cost of enforcing every face after the common first diagonal. -/
theorem all_faces (s : Shape m a b c h) (hn : n = depth m) :
    (stay n (top h) : ℤ) - walks m n (a,b,c) ≤
      loss n (h+c) + 2*loss n (h+b) + 3*side n (2*(m:ℤ)-a) := by
  -- Group the remaining diagonal and coordinate constraints to bound their union of failures.
  let T := both (cap L (h+b+c)) (cap otherL (h+a))
  let U := both (cap K (h+b)) T
  let W := both U (coords m a b c)
  have e : walks m n (a,b,c) = stay n (both (diag h (h+c)) W) := by
    rw [walk_box s (Nat.le_of_eq hn)]
    apply stay_congr
    intro p _
    simp only [both,diag,box,W,U,T,cap,otherL,coords,axis,and_assoc]
  rw [e]
  have d := drop_mono (n := n) (U := diag h (h+c)) (V := whole) W (fun _ _ _ => trivial)
  have u := drop_union n whole (cap K (h+b)) T
  rw [K_loss] at u
  change dropCount n whole U ≤ loss n (h+b) + dropCount n whole T at u
  have t : dropCount n whole T ≤ loss n (h+b) := last_loss s hn
  have v : dropCount n whole W ≤ dropCount n whole U + dropCount n whole (coords m a b c) :=
    drop_union .. 
  have w := coords_bound s n
  have f := drop_mono (cap J (h+c)) (n := n) (U := top h) (V := whole) (fun _ _ _ => trivial)
  rw [J_loss] at f
  change (stay n (top h) : ℤ) - stay n (diag h (h+c)) ≤ loss n (h+c) at f
  change (stay n (diag h (h+c)) : ℤ) - stay n (both (diag h (h+c)) W) ≤ _ at d
  omega


/-- A single binomial term from the adjacent diagonal difference bounds the diagonal loss below. -/
private theorem binomial_loss {r : ℕ} {k : ℤ} (hk : 0 ≤ k) (hr : k + r = n) :
    3^n * (Nat.choose (2*n+1) r : ℤ) ≤ loss n (k-1) := by
  have u := diagonal_increment n k.toNat
  rw [Int.toNat_of_nonneg hk,Nat.choose_symm_of_eq_add
    (show 2*n+1 = (n+1+k.toNat)+r by omega)] at u
  have w := loss_nonneg n k
  unfold loss at w ⊢
  omega

/-- A polynomial factor and rounding losses are absorbed by a strict
integer exponential comparison. -/
theorem side_small {s k : ℤ} {j : ℕ} (hn : 300 ≤ n)
    (hs : s+1 + j = n) (hj : 15*j ≤ n) (hk : 0 ≤ k)
    (far : (n:ℤ)+3*j ≤ 6*((n:ℤ)-k)+6) :
    28*side n s < loss n (k-1) := by
  -- Compare both losses through the same binomial index after clearing the weight.
  let r := ((n:ℤ)-k).toNat
  have h₁ := binomial_loss (n := n) (r := r) hk (by unfold r; omega)
  have h₂ := minimal_binomial hn hj (r := r) (by unfold r; omega) (by unfold r; omega)
  rw [mul_assoc,← mul_pow,show 4*30 = (120:ℕ) by decide,show n-j = (s+1).toNat by omega] at h₂
  have h₃ : 28*(120:ℤ)^n < 3^n * (Nat.choose (2*n+1) r : ℤ) * 28^(s+1).toNat :=
    by exact_mod_cast h₂
  have w := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (28:ℤ)^(s+1).toNat)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (28:ℤ)^(s+1).toNat)
  linarith only [side_bound n s,h₃,w]

/-- Under the stated length and site bounds, each margin from the first through second diagonal yields
the strict loss comparison. -/
theorem side_small_shape {k : ℤ} (s : Shape m a b c h) (hn : n = depth m)
    (large : 300 ≤ n) (wide : 5*a ≤ 2*(n:ℤ)) (outside : 2*(m:ℤ) < a+n)
    (hk : h ≤ k) (le : k ≤ h+c) :
    28*side n (2*(m:ℤ)-a) < loss n (k-1) := by
  simp only [Shape,depth] at s hn
  exact side_small (j := ((n:ℤ) - (2*(m:ℤ)-a) - 1).toNat) large
    (by omega) (by omega) (by omega) (by omega)

end
end Synergetics.FCC.History.Scalar

