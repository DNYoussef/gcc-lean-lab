import GrossmanKatz.Base
import Mathlib.Data.Real.CompleteField
import Mathlib.Algebra.Field.TransferInstance

/-! # Arithmetic attached to a generator
Non-Newtonian Calculus §§5.2–5.4, 6.1. The wrapper `Number α` keeps distinct
arithmetics on the same set from sharing incompatible typeclass instances.
The explicit operations on A in Base and the bundled ones coincide by reduction.

## What this file proves

A scale (`Scale A`, a bijection from the real numbers to a type `A`) turns `A` into a copy of the
reals. `Number alpha` is a one-field wrapper around `A`; its addition, multiplication, order and
completeness are copied across the bijection, so the operations are the explicit `add`, `mul`,
`lt` of `GrossmanKatz.Base`. The results are:

* `Number alpha` is a field, a linearly ordered field with the usual compatibility of order and
  arithmetic, and a conditionally complete one (every nonempty bounded-above set has a least
  upper bound). `ringIso` and `orderIso` are the identifications with the reals.
* Between any two generated arithmetics there is an order-preserving field isomorphism `change`,
  it is the only one (`change_unique`), and on values it is the conversion `convert`
  (`change_val`). `convert_add` and its relatives say that conversion respects the operations.
* For the geometric scale on the positive reals, addition is ordinary multiplication, subtraction
  is division, "multiplication" of x by y is x raised to the power log y, and the order is the
  usual order (`geo_add`, `geo_sub`, `geo_mul`, `geo_div`, `geo_lt`).

## Idea of the argument

Transport of structure. Each operation on `Number alpha` is defined by decoding to the reals,
operating there, and encoding back, so every axiom of the target structure follows from the
same axiom for the reals, with the bijection as the dictionary. Uniqueness of `change` is the
fact that two complete ordered fields have at most one order-preserving field isomorphism between
them; Mathlib proves it by comparing, for each element, the set of rationals below it (see
`LinearOrderedField.uniqueOrderRingIso` in `Mathlib.Algebra.Order.CompleteField`).

## How the route compares with the literature

Statement. That the real numbers are the only complete ordered field up to isomorphism, and that
this isomorphism is unique, is stated on the Wikipedia page [WikiRealNumber2026] (lead and the
section "Characterizing properties"). [GrossmanKatz1972], Sections 5.2-5.4, pp. 32-36, takes
the realm to be a subset of the reals. A generator maps the reals bijectively to that realm.
The operations and order on p. 34 use the same decode, operate, encode construction as here,
with the book restricting division to a nonzero divisor in the generated arithmetic. Its
Section 6.1, p. 38, uses two such arithmetics for arguments and values. Lean allows an
arbitrary carrier equivalent to the reals and totalizes division. Transporting a field
structure along a bijection is a general method, here supplied by Mathlib's `Equiv.field`.

Route. No published proof of either part was compared. The real-number reference
identifies the uniqueness statement only.

Scope. Only the field and order structure, completeness and the conversion maps are proved. The
wrapper does not carry a topology or a derivative; those are in other files.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972. Fourth printing, 1978, ISBN 0912938013.
* [WikiRealNumber2026] Wikipedia contributors, "Real number", Wikipedia, 2026 (lead, and the
  section "Characterizing properties", read).
-/
noncomputable section
open Set
namespace GK
variable {A B C : Type*}

/-- Turn any injective real generator `g` into a scale on its exact range: the map `x |-> g x`
is a bijection from the reals onto `range g` once the codomain is shrunk to its image. -/
def ofGenerator (g : ℝ → ℝ) (hg : Function.Injective g) : Scale (range g) :=
  Equiv.ofInjective g hg

/-- The value of the scale `ofGenerator g hg` at `x` is `g x` (true by definition). -/
@[simp] theorem ofGenerator_val (g : ℝ → ℝ) (hg : Function.Injective g) (x : ℝ) :
    (ofGenerator g hg x).val = g x := rfl

/-- The reals as seen through the scale `alpha`: a number is a point of `A`. A wrapper is used
so that different scales on the same set `A` get different, non-clashing instances. -/
structure Number (α : Scale A) where
  val : A

namespace Number
variable (α : Scale A)

/-- The bijection from `Number alpha` to the real numbers: decode with `alpha.symm`. Every
instance below is pulled back along this map. -/
def decode : Number α ≃ ℝ where
  toFun x := α.symm x.val
  invFun t := ⟨α t⟩
  left_inv x := by simp
  right_inv t := by simp

-- The field structure is copied from the reals along `decode alpha` (`Equiv.field`).
instance : Field (Number α) := (decode α).field
-- The order is the order of the decoded reals.
instance : LinearOrder (Number α) := LinearOrder.lift' (decode α) (decode α).injective

/-- `decode` is a ring isomorphism from `Number alpha` to the reals. -/
def ringIso : Number α ≃+* ℝ := (decode α).ringEquiv
/-- `decode` is an order isomorphism from `Number alpha` to the reals (the two orders agree by
definition). -/
def orderIso : Number α ≃o ℝ := ⟨decode α, Iff.rfl⟩

-- An injective map that preserves 0, 1, + and * and the order pulls the "ordered ring" laws back
-- from the reals: adding to both sides of an inequality, and multiplying by a positive number,
-- preserve it because they do so after decoding.
instance : IsStrictOrderedRing (Number α) :=
  Function.Injective.isStrictOrderedRing (decode α) (map_zero (ringIso α))
    (map_one (ringIso α)) (map_add (ringIso α)) (map_mul (ringIso α)) .rfl .rfl

-- Completeness is copied the same way: the supremum (infimum) of a set is the preimage of the
-- supremum (infimum) of its decoded image, since `orderIso` is an order isomorphism and so
-- carries least upper bounds to least upper bounds. The fields below are the defining properties
-- of a conditional supremum and infimum, each obtained from the real statement by transport.
instance : ConditionallyCompleteLinearOrder (Number α) where
  __ := (inferInstance : LinearOrder (Number α))
  __ := (inferInstance : Lattice (Number α))
  sSup s := (orderIso α).symm (sSup (orderIso α '' s))
  sInf s := (orderIso α).symm (sInf (orderIso α '' s))
-- The supremum is an upper bound of a bounded-above set.
  le_csSup s x hb hx :=
    ((orderIso α).isLUB_image.mp (isLUB_csSup ((show s.Nonempty from ⟨x, hx⟩).image _)
       ((orderIso α).bddAbove_image.mpr hb))).1 hx
-- The supremum is below every upper bound of a nonempty set.
  csSup_le s x hn hx :=
    ((orderIso α).isLUB_image.mp (isLUB_csSup (hn.image _)
       ((orderIso α).bddAbove_image.mpr ⟨x, hx⟩))).2 hx
-- The infimum is a lower bound of a bounded-below set.
  csInf_le s x hb hx :=
    ((orderIso α).isGLB_image.mp (isGLB_csInf ((show s.Nonempty from ⟨x, hx⟩).image _)
       ((orderIso α).bddBelow_image.mpr hb))).1 hx
-- The infimum is above every lower bound of a nonempty set.
  le_csInf s x hn hx :=
    ((orderIso α).isGLB_image.mp (isGLB_csInf (hn.image _)
       ((orderIso α).bddBelow_image.mpr ⟨x, hx⟩))).2 hx
-- Convention: Lean assigns the empty-set supremum to a set with no upper bound, and the empty-set
-- infimum to a set with no lower bound. The order isomorphism keeps the relevant bound condition,
-- so the real convention applies to the decoded image, and `image_empty` identifies the result
-- with the empty-set value.
  csSup_of_not_bddAbove s h := by
    rw [csSup_of_not_bddAbove (mt (orderIso α).bddAbove_image.mp h), image_empty]
  csInf_of_not_bddBelow s h := by
    rw [csInf_of_not_bddBelow (mt (orderIso α).bddBelow_image.mp h), image_empty]

-- The three structures above fit together, so Mathlib's bundled class for "a field like the
-- reals" is available with no further data.
instance : ConditionallyCompleteLinearOrderedField (Number α) := {}

/-- The order-preserving field isomorphism between any two generated arithmetics: decode with
`alpha`, then encode with `beta`. That it is the only one is `change_unique`. -/
def change (β : Scale B) : Number α ≃+*o Number β where
  toRingEquiv := (ringIso α).trans (ringIso β).symm
  map_le_map_iff' := by
    intro x y
    -- The ring map and the composite order map use the same underlying bijections. In this
    -- form, `simp` cancels the two order comparisons through the isomorphisms.
    change (orderIso β).symm ((orderIso α) x) ≤ (orderIso β).symm ((orderIso α) y) ↔ x ≤ y
    simp

/-- There is at most one order-preserving field isomorphism between two generated arithmetics, so
any such isomorphism equals `change`. This holds because both are complete ordered fields, and
Mathlib shows the space of such isomorphisms has at most one element. -/
theorem change_unique (β : Scale B) (h : Number α ≃+*o Number β) :
    h = change α β := Subsingleton.elim _ _

/-- On values, `change` is the conversion `convert` of `GrossmanKatz.Base`. -/
@[simp] theorem change_val (β : Scale B) (x : Number α) :
    (change α β x).val = convert α β x.val := rfl

variable {α}
-- The bundled operations on Number use the same coordinate formulas as the explicit operations
-- in Base, so the equalities below follow by unfolding the definitions.
/-- The zero of `Number alpha` is the point `alpha 0`. -/
@[simp] theorem zero_val : (0 : Number α).val = α 0 := rfl
/-- The one of `Number alpha` is the point `alpha 1`. -/
@[simp] theorem one_val : (1 : Number α).val = α 1 := rfl
/-- Addition in `Number alpha` is the explicit `add alpha` on values. -/
@[simp] theorem add_val (x y : Number α) : (x + y).val = add α x.val y.val := rfl
/-- Subtraction in `Number alpha` is the explicit `sub alpha` on values. -/
@[simp] theorem sub_val (x y : Number α) : (x - y).val = sub α x.val y.val := rfl
/-- Multiplication in `Number alpha` is the explicit `mul alpha` on values. -/
@[simp] theorem mul_val (x y : Number α) : (x * y).val = mul α x.val y.val := rfl
/-- Division in `Number alpha` is the explicit `div alpha` on values. -/
@[simp] theorem div_val (x y : Number α) : (x / y).val = div α x.val y.val := rfl
/-- Order in `Number alpha` is the explicit `lt alpha` on values. -/
theorem lt_iff (x y : Number α) : x < y ↔ lt α x.val y.val := Iff.rfl
end Number

variable (α : Scale A) (β : Scale B) (γ : Scale C)
/-- Converting from a scale to itself does nothing: decoding then encoding is the identity. -/
@[simp] theorem convert_self (x : A) : convert α α x = x := α.apply_symm_apply x
/-- Converting through `beta` on the way from `alpha` to `gamma` changes nothing: the two decodes
and encodes cancel in the middle. -/
@[simp] theorem convert_convert (x : A) :
    convert β γ (convert α β x) = convert α γ x := by simp [convert]
/-- Conversion between scales respects addition: both sides decode to the real addition of the
decoded inputs. -/
theorem convert_add (x y : A) :
    convert α β (add α x y) = add β (convert α β x) (convert α β y) := by simp [convert, add]
/-- Conversion between scales respects subtraction: both sides decode to the real subtraction of the
decoded inputs. -/
theorem convert_sub (x y : A) :
    convert α β (sub α x y) = sub β (convert α β x) (convert α β y) := by simp [convert, sub]
/-- Conversion between scales respects multiplication: both sides decode to the real multiplication of the
decoded inputs. -/
theorem convert_mul (x y : A) :
    convert α β (mul α x y) = mul β (convert α β x) (convert α β y) := by simp [convert, mul]
/-- Conversion between scales respects division: both sides decode to the real division of the
decoded inputs. -/
theorem convert_div (x y : A) :
    convert α β (div α x y) = div β (convert α β x) (convert α β y) := by simp [convert, div]
/-- Conversion between scales preserves and reflects the order, since both order tests are the
real order of the decoded values. -/
@[simp] theorem convert_lt (x y : A) :
    lt β (convert α β x) (convert α β y) ↔ lt α x y := by simp [convert, lt]

/-- Geometric addition of positive reals is ordinary multiplication, because exp turns a sum of
logarithms into a product. -/
@[simp] theorem geo_add (x y : Pos) :
    (add geometric x y).val = x.val * y.val := by
  simp [add, Real.exp_add, Real.exp_log x.property, Real.exp_log y.property]
/-- Geometric subtraction of positive reals is ordinary division: exp (log x - log y) = x / y. -/
@[simp] theorem geo_sub (x y : Pos) :
    (sub geometric x y).val = x.val / y.val := by
  simp [sub, Real.exp_sub, Real.exp_log x.property, Real.exp_log y.property]
/-- Geometric multiplication of positive reals is `x ^ (log y)`. It equals exp (log x * log y),
so it is symmetric in x and y even though the formula is not written symmetrically. -/
theorem geo_mul (x y : Pos) :
    (mul geometric x y).val = x.val ^ Real.log y.val := by
-- x ^ s is exp (log x * s) for positive x; the rest is the definition of `mul`.
  rw [Real.rpow_def_of_pos x.property]; rfl
/-- Geometric division of positive reals is `x ^ (1 / log y)`, written as the real power with
the inverse of `log y`. For y different from 1 it undoes geometric multiplication by y. At y = 1
the exponent is zero by Lean's convention 1/0 = 0, so the result is 1. -/
theorem geo_div (x y : Pos) :
    (div geometric x y).val = x.val ^ (Real.log y.val)⁻¹ := by
-- Rewrite the decoded quotient log x / log y as log x times the reciprocal of log y;
-- exponentiating gives the stated real power of x.
  simp [div, Real.rpow_def_of_pos x.property, div_eq_mul_inv]
/-- The geometric order on the positive reals is the usual order, since log is strictly
increasing. -/
@[simp] theorem geo_lt (x y : Pos) : lt geometric x y ↔ x.val < y.val :=
  Real.log_lt_log_iff x.property y.property
end GK
