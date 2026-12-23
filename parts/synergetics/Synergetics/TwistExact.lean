import Synergetics.TwistSharp

/-!
# Size of the first distinction for odd scales

The directed-path products count losses from the common box count.
Evaluating those products needs no further wall correction.
Even the numerical scale-seven calculation uses only the Lean kernel.

Here `odd_deficit` assumes an odd scale at least seven,
with twice the auxiliary parameter equal to the scale
minus one. The two pairs have matching endpoint data.
At the first discrepancy the change in surviving walks
is twice the change in walks joining the removed sites.

For that factor of two compare [SunEtAl2021], Lemma 3,
equation (16), specialized to two sites by comparing
coefficients. The binomial products in `deficit` count
box walks between the removed sites that the crystal excludes.
At scale seven `seven` gives agreement through length 28 and
a strict gap at 29.

References
[SunEtAl2021] Yang Sun, Wei Zhao and Junjie Zhou.
Structural Interventions in Networks.
Preprint, version 2, 2021. arxiv:2101.12420
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC
variable {m s : ℕ}

/-- Twice the difference of the two directed-path products, with subtraction in the natural numbers. -/
def deficit (m s : ℕ) :=
  2 * ((4*m-2+s).choose (2*m-1-s-1) * (4*m-2).choose (2*m-1-2) -
       (4*m-2+s).choose (2*m-1-s-2) * (4*m-2).choose (2*m-1-1))

/-- For offset two the first difference in surviving totals equals the explicit deficit. -/
theorem odd_deficit (e : Valid m 2 s) :
    deletedPair m (start m 2) (target m 2) (first m) + deficit m s =
    deletedPair m (start m 2) (other m 2) (first m) := by
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites e
  have x := pair_first_difference hp hq hp hr hpq hpr rfl (same_key m 2) (first m)
    (fun _ hi => hits_before e hi)
  -- Write the lost walks for each target as the difference between its box count and its crystal
  -- count.
  have loss (w : FCC.Point) (hw : w = target m 2 ∨ w = other m 2) :
      (crystal m).hit w (4*m-2+s) (start m 2) +
        count (clipped m) w (4*m-2+s) s (start m 2) =
      boxHit m w (4*m-2+s) (start m 2) := by
    apply hit_loss hp
    all_goals rcases hw with rfl|rfl <;> simp only [Valid,start,target,other] at * <;> omega
  have y := loss _ (.inl rfl)
  have z := loss _ (.inr rfl)
  have gap := bad_strict e
  rw [first_eq e] at x ⊢
  obtain ⟨hm,ha,hs⟩ := e
  -- At odd scale the bound in the reverse direction gives equality with the free directed count.
  have upper := odd_wall m s hm hs
  rw [clip_eq_y m 2 s hm ha hs] at upper
  have eq := Nat.le_antisymm (clip_le_free ..) upper
  -- Cancel the common box count. Strict order protects the natural-number subtraction.
  rw [box_identical,eq,count_target m 2 s hm ha hs] at y
  rw [clip_other m 2 s hm ha hs,count_other m 2 s hm ha hs] at z
  rw [clip_other m 2 s hm ha hs,count_other m 2 s hm ha hs,eq,count_target m 2 s hm ha hs] at gap
  unfold deficit
  omega

/-- Evaluate the four binomial coefficients at scale seven using factorials. -/
theorem seven_deficit : deficit 7 3 = 71850564528600 := by
  change 2*(Nat.choose 29 9 * Nat.choose 26 11 - Nat.choose 29 8 * Nat.choose 26 12) = _
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 29),
      Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 26),
      Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 29),
      Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 26)]
  decide +kernel

/-- The two displayed deletions tie through 28 steps, differ by 71850564528600 at step 29 and give
nonisomorphic graphs. -/
theorem seven :
    (∀ i ≤ 28, deletedPair 7 (14,2,1) (-12,-1,2) i = deletedPair 7 (14,2,1) (-12,1,-2) i) ∧
    deletedPair 7 (14,2,1) (-12,-1,2) 29 + 71850564528600 =
      deletedPair 7 (14,2,1) (-12,1,-2) 29 ∧
    ¬ (crystal 7).PairCardsIso (14,2,1) (-12,-1,2) (14,2,1) (-12,1,-2) := by
  have hp : start 7 2 = (14,2,1) := by decide
  have hq : target 7 2 = (-12,-1,2) := by decide
  have hr : other 7 2 = (-12,1,-2) := by decide
  have ht : first 7 = 29 := by decide
  rw [← hp,← hq,← hr,← ht]
  -- Substitute the witness with scale seven, offset two and auxiliary parameter three.
  have e : Valid 7 2 3 := by unfold Valid; decide
  have x := odd_deficit e
  rw [seven_deficit] at x
  exact ⟨fun i hi => deleted_before e (n := i) (by unfold first; omega),x,different_cards e⟩

end Synergetics.Vacancy.Twist
