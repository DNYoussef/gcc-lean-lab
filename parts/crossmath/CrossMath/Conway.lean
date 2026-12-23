import Mathlib.SetTheory.Surreal.Dyadic

/-!
# An infinite number, a bounded set with no supremum, and a positive infinitesimal

We construct the infinitesimal in Mathlib's quotient of numeric pre-games. The cut supplies
the dyadic bounds. The subsequent estimate for finite multiples uses ordered ring arithmetic.

Subtracting one from any upper bound still leaves room for every natural number, because the
bound also covers its successor. This proves `bounded_no_sup`. Conway [Conway2001], Chapter 0,
p. 13, gives the specific example of omega minus one.

A cut specifies numbers on either side of its value. Matusinski in [BerarducciEtAl2016], p.
3325, displays a cut for the reciprocal of omega with zero on the left and positive powers of
one half on the right. Here the right side also includes one. To prove `tiny_infinitesimal`,
compare each natural multiplier with the corresponding power of two. The proof needs no identity
for the product of the cut with omega.

References
[Conway2001] J. H. Conway, On Numbers and Games, 2nd ed., A K Peters, 2001, isbn:1-56881-127-6.
[BerarducciEtAl2016] A. Berarducci, P. Ehrlich and S. Kuhlmann, Mini-Workshop, Surreal Numbers,
Surreal Analysis, Hahn Fields and Derivations, Oberwolfach Reports 13, 2016,
doi:10.4171/OWR/2016/60.
-/

namespace CrossMath.Conway
open SetTheory

/-- Finite ordinals give the ordinary numeral in the surreal ring. -/
theorem finite_ordinal (n : ℕ) :
    Ordinal.toSurreal (n : Ordinal.{0}) = (n : Surreal.{0}) := by
  -- Build the two numerals in parallel. Each successor adds one in the surreal ring.
  have h : Surreal.mk (n : PGame.{0}) (PGame.numeric_nat n) = (n : Surreal.{0}) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      rfl
  -- Identify the underlying games for the finite ordinal and the natural numeral in the
  -- quotient.
  rw [← h]
  exact Surreal.mk_eq_mk.mpr (Ordinal.toPGame_natCast n)

/-- The first infinite ordinal interpreted as a surreal number. -/
noncomputable def omegaS : Surreal.{0} := Ordinal.toSurreal Ordinal.omega0

/-- Every natural numeral falls below the image of omega, by preservation of ordinal order. -/
theorem nat_lt_omegaS (n : ℕ) : (n : Surreal.{0}) < omegaS := by
  rw [← finite_ordinal]
  exact Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 n)

/-- The natural numbers have upper bounds but no least upper bound here. -/
theorem bounded_no_sup :
    BddAbove (Set.range (Nat.cast : ℕ → Surreal.{0})) ∧
    ¬ ∃ a, IsLUB (Set.range (Nat.cast : ℕ → Surreal.{0})) a := by
  -- The image of omega supplies an upper bound. Suppose there is a least one.
  refine ⟨⟨omegaS, Set.forall_mem_range.mpr fun n => (nat_lt_omegaS n).le⟩, ?_⟩
  rintro ⟨a, ha⟩
  -- For any n, use the bound at n plus one and transfer the unit to the other side.
  have lower : a - 1 ∈ upperBounds (Set.range (Nat.cast : ℕ → Surreal.{0})) := by
    rintro _ ⟨n, rfl⟩
    rw [le_sub_iff_add_le, ← Nat.cast_succ]
    exact ha.1 (Set.mem_range_self _)
  -- Leastness would now force the bound below a strictly smaller number.
  exact not_le_of_gt (sub_lt_self a zero_lt_one) (ha.2 lower)

/-- The Conway cut with sole left option zero and right options all 2⁻ⁿ. -/
def tinyGame : PGame.{0} := ⟨Unit, ℕ, fun _ => 0, PGame.powHalf⟩

/-- The cut defines a number because its options are numeric and each right option is positive. -/
theorem numeric_tiny : tinyGame.Numeric := by
  exact PGame.Numeric.mk (fun _ n => PGame.powHalf_pos n)
    (fun _ => PGame.numeric_zero) (fun n => PGame.numeric_powHalf n)

/-- Pass from the game to its value in the ordered ring of surreal numbers. -/
def tiny : Surreal.{0} := Surreal.mk tinyGame numeric_tiny

/-- The sole left option puts zero strictly below the value of the cut. -/
theorem tiny_pos : 0 < tiny :=
  Surreal.mk_moveLeft_lt_mk numeric_tiny ()

/-- Each right option bounds the cut strictly from above, however often one halves the unit. -/
theorem tiny_lt_dyadic (n : ℕ) : tiny < Surreal.powHalf n :=
  Surreal.mk_lt_mk_moveRight numeric_tiny n

/-- Every finite natural multiple of the cut is still below one. -/
theorem tiny_infinitesimal (n : ℕ) : (n : Surreal.{0}) * tiny < 1 := by
  -- The strict inequality even covers zero. Positivity of the cut preserves it on
  -- multiplication.
  have hn : (n : Surreal.{0}) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  calc
    _ < 2 ^ n * tiny := mul_lt_mul_of_pos_right hn tiny_pos
    -- Replacing the cut by its nth right option gives a product that doubles back to one.
    _ < 2 ^ n * Surreal.powHalf n :=
      mul_lt_mul_of_pos_left (tiny_lt_dyadic n) (pow_pos zero_lt_two n)
    _ = 1 := Surreal.nsmul_pow_two_powHalf n

end CrossMath.Conway
