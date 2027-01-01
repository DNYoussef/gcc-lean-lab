import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite Poisson summation

This is a textbook identity. No originality is claimed.

Take a finite additive commutative group G. Its addition is associative, has
a zero and negatives, and does not depend on order (a + b = b + a). A subgroup H contains zero
and is closed under addition and negatives. We use finite listings without
repetitions (Fintype) for G and, when summing over H, for H. Size means the
number of elements. The shift a is any element of G. The direct sum adds
the values of any complex-valued function f at the points a + h for h in H.

A character p assigns complex numbers to points, sends zero to one and turns
addition into multiplication. The zero character is the constant one function.
The annihilator consists of the characters whose restriction to H (their
values just on H) is that zero character. The Fourier transform hat f assigns
to p the sum over all x of f x times p (-x), with no division. The mirror sum
adds these coefficients over the annihilator, weighting each by p a.
The identity says that the size of G times the direct sum equals the size of H
times the mirror sum.

Now count nonzero terms at zero shift. If f is one everywhere, every point of H
contributes to the direct sum, but only the zero character contributes to the
mirror sum. If f is the point mass (one at zero and zero elsewhere), only the
point zero contributes to the direct sum, but every character in the annihilator
contributes to the mirror sum. For instance, in a square grid of pairs of
residues modulo ten, take H to be one coordinate axis. Both H and its
annihilator have size ten, so the count falls from ten to one in the first case
and rises from one to ten in the second. The theorems give the counts for every
G and H. If H is only zero, the first count does not fall. If H is all of G, the
second does not rise.

Remark (not proved here). Mathlib's Analysis/Fourier/PoissonSummation.lean proves
the version for sums over the integers of a continuous function on the real line,
under convergence conditions. Mathlib's
Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean applies it to a Gaussian
(a bell curve). The result is the theta function flip: the sums for scale a and
scale 1/a agree up to a factor of one over the square root of a.
-/

namespace CrossMath.FinitePoisson
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Sum f x times p (-x) over G, without dividing by the group size. -/
noncomputable def hat (f : G -> Complex) (p : AddChar G Complex) : Complex :=
  ∑ x, f x * p (-x)

/-- The group size times f a equals the sum of hat f p times p a over all characters. -/
private theorem inversion (f : G -> Complex) (a : G) :
    (Fintype.card G : Complex) * f a = ∑ p : AddChar G Complex, hat f p * p a := by
  classical
  simp only [hat, sum_mul, mul_assoc, <- AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [<- mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero, mul_ite, mul_zero]
  simp [mul_comm]

/-- The annihilator lists precisely the characters equal to one everywhere on H. -/
noncomputable def annihilator (H : AddSubgroup G) : Finset (AddChar G Complex) :=
  univ.filter fun p => p.compAddMonoidHom H.subtype = 0

variable (H : AddSubgroup G) [Fintype H]

/-- The group size times the sum of f over the points a + h, for h in H, equals
the subgroup size times the sum of hat f p times p a over the annihilator. -/
theorem shifted (f : G -> Complex) (a : G) :
    (Fintype.card G : Complex) * (∑ h : H, f (a + h.val)) =
      Fintype.card H * ∑ p ∈ annihilator H, hat f p * p a := by
  rw [mul_sum]
  simp_rw [inversion, AddChar.map_add_eq_mul, <- mul_assoc]
  rw [sum_comm, annihilator, sum_filter, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [<- mul_sum, show (∑ h : H, p h.val) = _ from
    AddChar.sum_eq_ite (p.compAddMonoidHom H.subtype)]
  split <;> simp [mul_comm]

/-- At zero shift, the group size times the sum on H equals the subgroup
size times the sum of hat f on the annihilator, so either sum determines the other. -/
theorem poisson (f : G -> Complex) :
    (Fintype.card G : Complex) * (∑ h : H, f h.val) =
      Fintype.card H * ∑ p ∈ annihilator H, hat f p := by
  simpa using shifted H f 0

/-- The point mass is one at zero and zero everywhere else. -/
noncomputable def spike (x : G) : Complex := by
  classical
  exact if x = 0 then 1 else 0

/-- Every character has point-mass Fourier coefficient one. -/
theorem hat_spike (p : AddChar G Complex) : hat spike p = 1 := by
  classical
  simp [hat, spike]

/-- The annihilator size times the subgroup size equals the group size,
so dividing by either factor recovers the other. -/
theorem card_annihilator :
    (annihilator H).card * Fintype.card H = Fintype.card G := by
  classical
  have e := poisson H spike
  simp [hat_spike, spike, mul_comm] at e
  rw [mul_comm]
  exact_mod_cast e.symm

/-- For the constant one function at zero shift, every one of the Fintype.card H
terms of the sum over H is nonzero, and exactly one term of the sum over the
annihilator is nonzero. -/
theorem constant_counts :
    And ((univ.filter fun _ : H => Ne (1 : Complex) 0).card = Fintype.card H)
      (((annihilator H).filter fun p => Ne (hat (fun _ => 1) p) 0).card = 1) := by
  classical
  have coef (p : AddChar G Complex) :
      hat (fun _ => 1) p = if p = 0 then (Fintype.card G : Complex) else 0 := by
    simpa [hat] using (Equiv.sum_comp (Equiv.neg G) p).trans p.sum_eq_ite
  have single : ((annihilator H).filter fun p => Ne (hat (fun _ => 1) p) 0) = {0} := by
    ext p
    by_cases hp : p = 0
    { subst p
      have hz : (0 : AddChar G Complex).compAddMonoidHom H.subtype = 0 := by
        ext
        simp
      simp [annihilator, hz, coef, Fintype.card_ne_zero] }
    simp [coef, hp]
  simp [single]

/-- For the point mass, exactly one direct term and all mirror terms are nonzero.
The mirror count is the group size divided by the subgroup size. -/
theorem spike_counts :
    And ((univ.filter fun h : H => Ne (spike h.val) 0).card = 1)
      (((annihilator H).filter fun p => Ne (hat spike p) 0).card =
        Fintype.card G / Fintype.card H) := by
  classical
  constructor
  { have single : (univ.filter fun h : H => Ne (spike h.val) 0) = {0} := by
      ext h
      simp [spike]
    rw [single, card_singleton] }
  simp only [hat_spike, ne_eq, one_ne_zero, not_false_eq_true, filter_true]
  rw [<- card_annihilator H, Nat.mul_div_cancel _ (Fintype.card_pos)]

end CrossMath.FinitePoisson
