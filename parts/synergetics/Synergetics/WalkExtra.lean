import Synergetics.WalkWindow

/-!
# The additional walls in the one-round tie

In the last possible tie two sites lie on a common diagonal wall. An old wall
has slack k and can first be crossed at step k+1. At step k+2 there may be
zero, one or two further walls to count. A wall with slack k+1 excludes
exactly 2^(k+2) - (k+3) words that survive the first two. Greater slack gives
zero loss at this round. The proof uses a two-letter recurrence on the slacks.

The step set is the one in [Koutschan2013], Section 1.2, (1).
For a word that reaches a further wall at its first possible
exit, the shared diagonal leaves just two types of step in
the cases below. One uses a unit of the old slack and the other
uses none. With two more steps than units of slack, the invalid
words are the one that always spends a unit and those that skip
spending exactly once.

In `sq_extra` and `diag_extra` the two further walls have disjoint
losses. Each contributes only at slack k+1, with first exit at k+2. The bound
in `late_gap` compares a difference of at most one such loss
on the left with the correction from the two original walls.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/

set_option autoImplicit false
namespace Synergetics.FCC.History

/-- An integer height on walk displacements. -/
private abbrev Form := Point → Int

/-- Twice the first coordinate puts its largest increment at two. -/
private def twoX (p : Point) : Int := 2 * X p
/-- Twice the second coordinate gives the same height scale. -/
private def twoY (p : Point) : Int := 2 * Y p

/-- Twice the height, so that maximal steps have increment two for either type of face. -/
private def margin (old : Form) (r : Int) : Window :=
  fun p => H p ≤ 0 ∧ old p ≤ 2*r

/-- Select maximal moves parallel to the shared boundary and weight them by the old slack they use. -/
private def weight (old wall : Form) (a b : Nat) (d : Point) : Nat :=
  if wall d = 2 ∧ H d = 0 then (if old d = 2 then a else b) else 0

/-- A maximal increment of the new wall cannot decrease H. Exactly two
directions have maximal increment while preserving H. One of those uses
a unit of slack at the old wall. -/
private structure Angle (old wall : Form) : Prop where
  linear : ∀ d p, old (shift d p) = old d + old p ∧ wall (shift d p) = wall d + wall p
  base : old (0,0,0) = 0 ∧ wall (0,0,0) = 0
  bound : ∀ n p, Reach n p →
    wall p ≤ 2*(n : Int) ∧ wall p % 2 = 0 ∧ (wall p = 2*(n : Int) → 0 ≤ H p)
  letters : ∀ d ∈ moves, wall d ≤ 2 ∧ (wall d = 2 →
    0 ≤ H d ∧ (H d = 0 → old d = 0 ∨ old d = 2))
  sum : ∀ a b, (moves.map (weight old wall a b)).sum = a+b

/-- Check the two surviving move types for an old first-coordinate wall and the J diagonal. -/
private theorem angle_J : Angle twoX J := by
  constructor
  · intro d p
    simp only [twoX, X, J, shift]
    omega
  · decide
  · intro n p hp
    unfold Reach at hp
    unfold J H
    omega
  · decide
  · intro a b
    simp [moves, weight, twoX, X, J, H, Nat.add_comm]

/-- Check the two types for an old first-coordinate wall and the K diagonal. -/
private theorem angle_K : Angle twoX K := by
  constructor
  · intro d p
    simp only [twoX, X, K, shift]
    omega
  · decide
  · intro n p hp
    unfold Reach at hp
    unfold K H
    omega
  · decide
  · intro a b
    simp [moves, weight, twoX, X, K, H, Nat.add_comm]

/-- Check the two types for an old J diagonal and the first-coordinate wall. -/
private theorem angle_X : Angle J twoX := by
  constructor
  · intro d p
    simp only [twoX, X, J, shift]
    omega
  · decide
  · intro n p hp
    unfold Reach at hp
    unfold twoX X H
    omega
  · decide
  · intro a b
    simp [moves, weight, twoX, X, J, H, Nat.add_comm]

/-- Check the two types for an old J diagonal and the second-coordinate wall. -/
private theorem angle_Y : Angle J twoY := by
  constructor
  · intro d p
    simp only [twoY, Y, J, shift]
    omega
  · decide
  · intro n p hp
    unfold Reach at hp
    unfold twoY Y H
    omega
  · decide
  · intro a b
    simp [moves, weight, twoY, Y, J, H, Nat.add_comm]

/-- Count words respecting the old margin and reaching the largest possible new height. -/
private noncomputable def hit (old wall : Form) (n : Nat) (r : Int) : Nat :=
  finish n (margin old r) (fun p => margin old r p ∧ wall p = 2*(n : Int))

variable {A W V : Form}

/-- The sum of coordinates is additive under a displacement. -/
private theorem H_shift (d p : Point) : H (shift d p) = H d + H p := by
  simp only [H, shift]
  omega

/-- A contributing first letter spends either one unit of slack or none. -/
private theorem hit_step (a : Angle A W) (n : Nat) {r : Int} (hr : 0 ≤ r) :
    hit A W (n+1) r = hit A W n (r-1) + hit A W n r := by
  have cut : margin A r (0,0,0) := ⟨by decide, by rw [a.base.1]; omega⟩
  -- Rewrite the target as the two contributions selected by the angle condition.
  rw [← a.sum (hit A W n (r-1)) (hit A W n r)]
  unfold hit
  rw [finish_step _ _ _ cut]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  obtain ⟨hmax,ht⟩ := a.letters d hd
  have hw (p : Point) := (a.linear d p).2
  have ha (p : Point) := (a.linear d p).1
  unfold weight
  split
  · rename_i h
    obtain ⟨hw2,h0⟩ := h
    have hh := (ht hw2).2 h0
    -- For a maximal move along the shared wall, update the old slack according to its increment.
    split
    · rename_i h2
      apply finish_congr
      · intro i _ p _
        simp only [pull, margin, H_shift, ha, h2, h0]
        omega
      · intro p _
        simp only [pull, margin, H_shift, ha, hw, h2, h0, hw2]
        omega
    · rename_i h2
      apply finish_congr
      · intro i _ p _
        simp only [pull, margin, H_shift, ha, h0]
        omega
      · intro p _
        simp only [pull, margin, H_shift, ha, hw, h0, hw2]
        omega
  · rename_i h
    -- Every other move misses the required final height or violates the shared bound.
    apply finish_zero
    intro p hp
    have hx := a.bound n p hp
    simp only [pull, margin, H_shift, hw]
    omega

/-- With at least one slack unit per step every binary choice survives. -/
private theorem hit_full (a : Angle A W) (n : Nat) {r : Int} (hr : (n:Int) ≤ r) :
    hit A W n r = 2^n := by
  induction n generalizing r with
  | zero =>
    have he : margin A r (0,0,0) ∧ W (0,0,0) = 2*((0:Nat):Int) := by
      simp only [margin, H, a.base.1, a.base.2]
      omega
    rw [hit, finish, if_pos he, Nat.pow_zero]
  | succ n ih =>
    rw [hit_step a n (by omega), ih (by omega), ih (by omega), Nat.pow_succ]
    omega

/-- One missing slack unit excludes only the word that spends a unit at every step. -/
private theorem hit_short (a : Angle A W) (n : Nat) :
    hit A W n ((n:Int)-1) + 1 = 2^n := by
  induction n with
  | zero =>
    have he : ¬(margin A (((0:Nat):Int)-1) (0,0,0) ∧ W (0,0,0) = 2*((0:Nat):Int)) := by
      simp only [margin, a.base.1]
      omega
    rw [hit, finish, if_neg he, Nat.pow_zero]
  | succ n ih =>
    rw [show ((n+1:Nat):Int)-1 = (n:Int) by omega,
      hit_step a _ (by omega), hit_full a n (r := n) (by omega), Nat.pow_succ]
    omega

/-- With two missing units, exclude the word spending every time and the words skipping once. -/
private theorem hit_count (a : Angle A W) (k : Nat) :
    hit A W (k+2) k = 2^(k+2)-(k+3) := by
  -- Track the excluded count additively before using natural number subtraction.
  have diff (n : Nat) : hit A W n ((n:Int)-2) + (n+1) = 2^n := by
    induction n with
    | zero =>
      have he : ¬(margin A (((0:Nat):Int)-2) (0,0,0) ∧ W (0,0,0) = 2*((0:Nat):Int)) := by
        simp only [margin, a.base.1]
        omega
      rw [hit, finish, if_neg he, Nat.pow_zero]
    | succ n ih =>
      cases n with
      | zero =>
        have h : ¬margin A (((1:Nat):Int)-2) (0,0,0) := by
          simp only [margin, a.base.1]
          omega
        rewrite [hit, finish, if_neg h]
        decide
      | succ n =>
        -- The branch spending no slack reduces to the one-unit deficit at the shorter length.
        have ha := hit_short a (n+1)
        rw [show ((n+1+1:Nat):Int)-2 = ((n+1:Nat):Int)-1 by omega,
          hit_step a _ (by omega), Nat.pow_succ,
          show ((n+1:Nat):Int)-1-1 = ((n+1:Nat):Int)-2 by omega]
        omega
  have h := diff (k+2)
  rw [show ((k+2:Nat):Int)-2 = (k:Int) by omega] at h
  omega

/-- A wall at distance k+2 can only be crossed by taking a maximal step
every time. A more distant wall has no influence on this count. -/
private theorem final_loss (a : Angle A W) (k : Nat) (u : Int) (hu : (k:Int)+1 ≤ u) :
    finish (k+2) (margin A k) (fun p => margin A k p ∧ 2*u < W p) =
    (if u = (k:Int)+1 then 1 else 0) * (2^(k+2) - (k+3)) := by
  split
  · rename_i he
    -- At the smallest allowed distance a violation requires the maximum possible height.
    rw [Nat.one_mul, ← hit_count a k]
    apply finish_congr
    · exact fun _ _ _ _ => Iff.rfl
    · intro p hp
      have b := a.bound (k+2) p hp
      unfold margin
      omega
  · rename_i he
    rw [Nat.zero_mul]
    -- A farther wall cannot exclude an endpoint at this length.
    apply finish_zero
    intro p hp
    have b := a.bound (k+2) p hp
    omega

/-- Add two more height bounds to the original margin. -/
private def extended (A W V : Form) (k u v : Int) : Window :=
  fun p => margin A k p ∧ W p ≤ 2*u ∧ V p ≤ 2*v

/-- When the two maximal events are disjoint their lost counts add without overlap. -/
private theorem two_extra (a : Angle A W) (b : Angle A V)
    (k : Nat) (u v : Int) (hu : (k:Int)+1 ≤ u) (hv : u ≤ v)
    (hd : ∀ p, Reach (k+2) p → margin A k p →
      W p = 2*((k+2:Nat):Int) → V p ≠ 2*((k+2:Nat):Int)) :
    stay (k+2) (extended A W V k u v) +
      ((if u = (k:Int)+1 then 1 else 0) + (if v = (k:Int)+1 then 1 else 0)) *
      (2^(k+2) - (k+3)) = stay (k+2) (margin A k) := by
  -- Both extra bounds hold on every shorter prefix.
  have restrict :
      stay (k+2) (extended A W V k u v) =
      finish (k+2) (margin A k) (extended A W V k u v) := by
    apply finish_congr
    · intro i hi p hp
      have f := (a.bound i p hp).1
      have g := (b.bound i p hp).1
      unfold extended margin
      omega
    · exact fun _ _ => Iff.rfl
  -- Split off the first loss and then the second, using the disjointness hypothesis.
  have one := finish_split (n := k+2) (B := margin A k) (E := margin A k)
    (F := fun p => margin A k p ∧ W p ≤ 2*u)
    (G := fun p => margin A k p ∧ 2*u < W p)
    (by intro p _; unfold margin; omega)
  have two := finish_split (n := k+2) (B := margin A k)
    (E := fun p => margin A k p ∧ W p ≤ 2*u)
    (F := extended A W V k u v)
    (G := fun p => margin A k p ∧ 2*v < V p)
    (by
      intro p hp
      have f := a.bound (k+2) p hp
      have g := b.bound (k+2) p hp
      have x := hd p hp
      unfold extended margin at *
      omega)
  rw [restrict, Nat.add_mul, ← final_loss a k u hu, ← final_loss b k v (by omega)]
  unfold stay
  rw [one, two]
  omega

/-- A square cut at k+1 with zero, one or two additional diagonal cuts at k+2. -/
theorem sq_extra (k : Nat) (u v : Int) (hu : (k:Int)+1 ≤ u) (hv : u ≤ v) :
    stay (k+2) (sqPlus k u v) +
      ((if u = (k:Int)+1 then 1 else 0) + (if v = (k:Int)+1 then 1 else 0)) *
      (2^(k+2) - (k+3)) = stay (k+2) (sq 0 k) := by
  have h₁ : stay (k+2) (sqPlus k u v) = stay (k+2) (extended twoX J K k u v) := by
    apply stay_congr
    intro p _
    unfold sqPlus sq extended margin twoX
    omega
  have h₂ : stay (k+2) (sq 0 k) = stay (k+2) (margin twoX k) := by
    apply stay_congr
    intro p _
    unfold sq margin twoX
    omega
  rw [h₁, h₂]
  -- Simultaneous maximal heights of J and K would exceed the reach bound.
  apply two_extra angle_J angle_K k u v hu hv
  intro p hp _ h
  unfold Reach at hp
  unfold J at h
  unfold K
  omega

/-- A diagonal cut at k+1 with zero, one or two additional square cuts at k+2. -/
theorem diag_extra (k : Nat) (u v : Int) (hu : (k:Int)+1 ≤ u) (hv : u ≤ v) :
    stay (k+2) (diagPlus k u v) +
      ((if u = (k:Int)+1 then 1 else 0) + (if v = (k:Int)+1 then 1 else 0)) *
      (2^(k+2) - (k+3)) = stay (k+2) (diag 0 k) := by
  have h₁ : stay (k+2) (diagPlus k u v) = stay (k+2) (extended J twoX twoY k u v) := by
    apply stay_congr
    intro p _
    unfold diagPlus diag extended margin twoX twoY
    omega
  have h₂ : stay (k+2) (diag 0 k) = stay (k+2) (margin J k) := by
    apply stay_congr
    intro p _
    unfold diag margin
    omega
  rw [h₁, h₂]
  -- The shared diagonal and the reach bounds rule out simultaneous coordinate maxima.
  apply two_extra angle_X angle_Y k u v hu hv
  intro p hp hm h
  unfold Reach at hp
  unfold margin H at hm
  unfold twoX X at h
  unfold twoY Y
  omega

/-- Even one additional new wall cannot offset the difference contributed
by the older wall at round k+2. -/
theorem late_gap {k : Nat} {a b : Nat} (h : a ≤ b+1) :
    a * (2^(k+2) - (k+3)) < b * (2^(k+2) - (k+3)) + (k+1)*2^(k+1) := by
  -- It suffices to bound one extra loss by the two-wall correction.
  have basic : 2^(k+2) - (k+3) < (k+1)*2^(k+1) := by
    by_cases hk : k = 0
    · subst k
      decide
    have hp : 0 < 2^(k+1) := Nat.pow_pos (by decide)
    have lower : 2*2^(k+1) ≤ (k+1)*2^(k+1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ 2 (k+1)]
    omega
  have upper := Nat.mul_le_mul_right (2^(k+2) - (k+3)) h
  rw [Nat.add_mul, Nat.one_mul] at upper
  omega

end Synergetics.FCC.History
