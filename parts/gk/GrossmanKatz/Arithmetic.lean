import GrossmanKatz.Base
import Mathlib.Data.Real.CompleteField
import Mathlib.Algebra.Field.TransferInstance

/-! # Arithmetic attached to a generator
Non-Newtonian Calculus §§5.2–5.4, 6.1. The wrapper `Number α` keeps distinct
arithmetics on the same set from sharing incompatible typeclass instances.
The explicit operations on A in Base and the bundled ones coincide by reduction.
-/
noncomputable section
open Set
namespace GK
variable {A B C : Type*}

/-- Turn any injective real generator into a scale on its exact range. -/
def ofGenerator (g : ℝ → ℝ) (hg : Function.Injective g) : Scale (range g) :=
  Equiv.ofInjective g hg

@[simp] theorem ofGenerator_val (g : ℝ → ℝ) (hg : Function.Injective g) (x : ℝ) :
    (ofGenerator g hg x).val = g x := rfl

structure Number (α : Scale A) where
  val : A

namespace Number
variable (α : Scale A)

def decode : Number α ≃ ℝ where
  toFun x := α.symm x.val
  invFun t := ⟨α t⟩
  left_inv x := by simp
  right_inv t := by simp

instance : Field (Number α) := (decode α).field
instance : LinearOrder (Number α) := LinearOrder.lift' (decode α) (decode α).injective

def ringIso : Number α ≃+* ℝ := (decode α).ringEquiv
def orderIso : Number α ≃o ℝ := ⟨decode α, Iff.rfl⟩

instance : IsStrictOrderedRing (Number α) :=
  Function.Injective.isStrictOrderedRing (decode α) (map_zero (ringIso α))
    (map_one (ringIso α)) (map_add (ringIso α)) (map_mul (ringIso α)) .rfl .rfl

instance : ConditionallyCompleteLinearOrder (Number α) where
  __ := (inferInstance : LinearOrder (Number α))
  __ := (inferInstance : Lattice (Number α))
  sSup s := (orderIso α).symm (sSup (orderIso α '' s))
  sInf s := (orderIso α).symm (sInf (orderIso α '' s))
  le_csSup s x hb hx :=
    ((orderIso α).isLUB_image.mp (isLUB_csSup ((show s.Nonempty from ⟨x, hx⟩).image _)
       ((orderIso α).bddAbove_image.mpr hb))).1 hx
  csSup_le s x hn hx :=
    ((orderIso α).isLUB_image.mp (isLUB_csSup (hn.image _)
       ((orderIso α).bddAbove_image.mpr ⟨x, hx⟩))).2 hx
  csInf_le s x hb hx :=
    ((orderIso α).isGLB_image.mp (isGLB_csInf ((show s.Nonempty from ⟨x, hx⟩).image _)
       ((orderIso α).bddBelow_image.mpr hb))).1 hx
  le_csInf s x hn hx :=
    ((orderIso α).isGLB_image.mp (isGLB_csInf (hn.image _)
       ((orderIso α).bddBelow_image.mpr ⟨x, hx⟩))).2 hx
  csSup_of_not_bddAbove s h := by
    rw [csSup_of_not_bddAbove (mt (orderIso α).bddAbove_image.mp h), image_empty]
  csInf_of_not_bddBelow s h := by
    rw [csInf_of_not_bddBelow (mt (orderIso α).bddBelow_image.mp h), image_empty]

instance : ConditionallyCompleteLinearOrderedField (Number α) := {}

/-- The unique order and field isomorphism between any two generated arithmetics. -/
def change (β : Scale B) : Number α ≃+*o Number β where
  toRingEquiv := (ringIso α).trans (ringIso β).symm
  map_le_map_iff' := by
    intro x y
    change (orderIso β).symm ((orderIso α) x) ≤ (orderIso β).symm ((orderIso α) y) ↔ x ≤ y
    simp

theorem change_unique (β : Scale B) (h : Number α ≃+*o Number β) :
    h = change α β := Subsingleton.elim _ _

@[simp] theorem change_val (β : Scale B) (x : Number α) :
    (change α β x).val = convert α β x.val := rfl

variable {α}
@[simp] theorem zero_val : (0 : Number α).val = α 0 := rfl
@[simp] theorem one_val : (1 : Number α).val = α 1 := rfl
@[simp] theorem add_val (x y : Number α) : (x + y).val = add α x.val y.val := rfl
@[simp] theorem sub_val (x y : Number α) : (x - y).val = sub α x.val y.val := rfl
@[simp] theorem mul_val (x y : Number α) : (x * y).val = mul α x.val y.val := rfl
@[simp] theorem div_val (x y : Number α) : (x / y).val = div α x.val y.val := rfl
theorem lt_iff (x y : Number α) : x < y ↔ lt α x.val y.val := Iff.rfl
end Number

variable (α : Scale A) (β : Scale B) (γ : Scale C)
@[simp] theorem convert_self (x : A) : convert α α x = x := α.apply_symm_apply x
@[simp] theorem convert_convert (x : A) :
    convert β γ (convert α β x) = convert α γ x := by simp [convert]
theorem convert_add (x y : A) :
    convert α β (add α x y) = add β (convert α β x) (convert α β y) := by simp [convert, add]
theorem convert_sub (x y : A) :
    convert α β (sub α x y) = sub β (convert α β x) (convert α β y) := by simp [convert, sub]
theorem convert_mul (x y : A) :
    convert α β (mul α x y) = mul β (convert α β x) (convert α β y) := by simp [convert, mul]
theorem convert_div (x y : A) :
    convert α β (div α x y) = div β (convert α β x) (convert α β y) := by simp [convert, div]
@[simp] theorem convert_lt (x y : A) :
    lt β (convert α β x) (convert α β y) ↔ lt α x y := by simp [convert, lt]

@[simp] theorem geo_add (x y : Pos) :
    (add geometric x y).val = x.val * y.val := by
  simp [add, Real.exp_add, Real.exp_log x.property, Real.exp_log y.property]
@[simp] theorem geo_sub (x y : Pos) :
    (sub geometric x y).val = x.val / y.val := by
  simp [sub, Real.exp_sub, Real.exp_log x.property, Real.exp_log y.property]
theorem geo_mul (x y : Pos) :
    (mul geometric x y).val = x.val ^ Real.log y.val := by
  rw [Real.rpow_def_of_pos x.property]; rfl
theorem geo_div (x y : Pos) :
    (div geometric x y).val = x.val ^ (Real.log y.val)⁻¹ := by
  simp [div, Real.rpow_def_of_pos x.property, div_eq_mul_inv]
@[simp] theorem geo_lt (x y : Pos) : lt geometric x y ↔ x.val < y.val :=
  Real.log_lt_log_iff x.property y.property
end GK
