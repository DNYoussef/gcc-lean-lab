import Mathlib.SetTheory.Surreal.Dyadic

/-!
# An infinite number, a bounded set with no supremum, and a positive infinitesimal

All constructions use mathlib's actual quotient of numeric pre-games. Only
ordered-ring operations are needed, even for the infinitesimal.
-/

namespace CrossMath.Conway
open SetTheory

/-- Finite ordinals give the ordinary numeral in the surreal ring. -/
theorem finite_ordinal (n : ℕ) :
    Ordinal.toSurreal (n : Ordinal.{0}) = (n : Surreal.{0}) := by
  have h : Surreal.mk (n : PGame.{0}) (PGame.numeric_nat n) = (n : Surreal.{0}) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      rfl
  rw [← h]
  exact Surreal.mk_eq_mk.mpr (Ordinal.toPGame_natCast n)

/-- The first infinite ordinal interpreted as a surreal number. -/
noncomputable def omegaS : Surreal.{0} := Ordinal.toSurreal Ordinal.omega0

theorem nat_lt_omegaS (n : ℕ) : (n : Surreal.{0}) < omegaS := by
  rw [← finite_ordinal]
  exact Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 n)

/-- The natural numbers have upper bounds but no least upper bound here. -/
theorem bounded_no_sup :
    BddAbove (Set.range (Nat.cast : ℕ → Surreal.{0})) ∧
    ¬ ∃ a, IsLUB (Set.range (Nat.cast : ℕ → Surreal.{0})) a := by
  refine ⟨⟨omegaS, Set.forall_mem_range.mpr fun n => (nat_lt_omegaS n).le⟩, ?_⟩
  rintro ⟨a, ha⟩
  have lower : a - 1 ∈ upperBounds (Set.range (Nat.cast : ℕ → Surreal.{0})) := by
    rintro _ ⟨n, rfl⟩
    rw [le_sub_iff_add_le, ← Nat.cast_succ]
    exact ha.1 (Set.mem_range_self _)
  exact not_le_of_gt (sub_lt_self a zero_lt_one) (ha.2 lower)

/-- The Conway cut with sole left option zero and right options all 2⁻ⁿ. -/
def tinyGame : PGame.{0} := ⟨Unit, ℕ, fun _ => 0, PGame.powHalf⟩

theorem numeric_tiny : tinyGame.Numeric := by
  exact PGame.Numeric.mk (fun _ n => PGame.powHalf_pos n)
    (fun _ => PGame.numeric_zero) (fun n => PGame.numeric_powHalf n)

def tiny : Surreal.{0} := Surreal.mk tinyGame numeric_tiny

theorem tiny_pos : 0 < tiny :=
  Surreal.mk_moveLeft_lt_mk numeric_tiny ()

theorem tiny_lt_dyadic (n : ℕ) : tiny < Surreal.powHalf n :=
  Surreal.mk_lt_mk_moveRight numeric_tiny n

/-- Every finite natural multiple of the cut is still below one. -/
theorem tiny_infinitesimal (n : ℕ) : (n : Surreal.{0}) * tiny < 1 := by
  have hn : (n : Surreal.{0}) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  calc
    _ < 2 ^ n * tiny := mul_lt_mul_of_pos_right hn tiny_pos
    _ < 2 ^ n * Surreal.powHalf n :=
      mul_lt_mul_of_pos_left (tiny_lt_dyadic n) (pow_pos zero_lt_two n)
    _ = 1 := Surreal.nsmul_pow_two_powHalf n

end CrossMath.Conway
