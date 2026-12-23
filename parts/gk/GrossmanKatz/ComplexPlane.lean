import GrossmanKatz.Arithmetic
import GrossmanKatz.Fitting

/-!
# Complex numbers on generated axes

Non-Newtonian Calculus, Note 7, The First Nonlinear System §9.3, and
Bigeometric Calculus §9.2. A point carries both scales in its type.
Decoding its axes separately identifies this field with the ordinary complex
numbers and its generated modulus with the encoded Euclidean norm.

## What this file proves

* `ComplexPlane alpha beta` is a pair `(re, im)` with `re : A`, `im : B`. The map `decode` sends
  it to the complex number `alpha.symm re + i * beta.symm im`; it is a bijection, so the pair
  type is a field (`Field`) and `ringIso` is a ring isomorphism with the complex numbers.
* The imaginary unit `I = (alpha 0, beta 1)` squares to `-1` (`I_sq`); `embed` puts the
  arithmetic `Number alpha` in as the real axis.
* Formulas for the operations on coordinates: addition acts coordinatewise through generated
  addition (`add_re`, `add_im`) and multiplication is `mul_re`, `mul_im`, the formula for complex
  multiplication in decoded coordinates, re-encoded.
* The generated modulus (`modulus`) is the encoded Euclidean norm of the decoded complex number:
  `modulus_formula`, `modulus_distance`, `modulus_sub`, `modulus_mul` (multiplicative),
  `modulus_triangle` (triangle inequality in the non-strict generated order, written on decoded
  values) and `modulus_eq_zero_iff`.
* Concrete formulas for the exponential-type pair (`classical` real axis, `geometric` imaginary
  axis) and the bigeometric pair (both axes geometric).

## Idea of the argument

Transport of structure. Decode both axes to reals, view the pair as a complex number, do the
complex operation, and encode back. Every field axiom, the norm properties and the triangle
inequality are therefore the ones for the complex numbers, with `decode` as the dictionary. The
concrete formulas then follow by unfolding the generated operations for the geometric scale
(`exp` and `log`) and rewriting powers as `exp (y * log x)`.

## How the route compares with the literature

Statement. [Degirmen2021] (Section 1) describes the generated complex plane using pairs,
coordinatewise addition in the two arithmetics, complex multiplication and a multiplicative
generated norm. Write the stored pair as (alpha a, beta b) with real coordinates a and b.
For pairs with coordinates (a,b) and (c,d), the product has stored components
(alpha(ac - bd), beta(ad + bc)). The first pair has norm beta(sqrt(a^2 + b^2)).
These are the formulas of `mul_re`, `mul_im`, `modulus_formula` and `modulus_mul`.
The paper attributes the field to Tekin and Basar. [GrossmanKatz1972], Note 7 to p. 78,
p. 88, already gives the two-scale pair operations, the embedded real axis and the square
of the imaginary unit, and leaves the choice of modulus open. [Grossman1979], Sect. 9.3,
p. 77, and [Grossman1983], Sect. 9.2, pp. 89-90, give the exponential and bigeometric
specializations, respectively. Both use generated distance to the origin as the modulus.

Route. The book passages state the field operations. Lean transports the structure along the
bijection with `C` and proves the modulus laws from the ordinary complex norm.

Scope. The triangle inequality expresses the non-strict generated order through `beta.symm`
using the real order on decoded coordinates. The file concerns field and modulus properties.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972. Fourth printing, July 1978, ISBN 0912938013.
* [Grossman1979] M. Grossman, "The First Nonlinear System of Differential and Integral Calculus",
  Mathco, Rockport, Massachusetts, first printing, December 1979.
* [Grossman1983] M. Grossman, "Bigeometric Calculus: A System with a Scale-Free Derivative",
  Archimedes Foundation, first printing, 1983.
* [Degirmen2021] N. Degirmen, "Non-Newtonian Approach to C*-Algebras", arXiv, 2021,
  arXiv:2107.07010 (Section 1, definitions of the complex field and its norm, read in the HTML
  version).
-/

noncomputable section
namespace GK

variable {A B : Type*}

/-- A point of the generated complex plane: a real part in the realm `A` and an imaginary part
in the realm `B`, each carrying its own scale. -/
structure ComplexPlane (α : Scale A) (β : Scale B) where
  re : A
  im : B

namespace ComplexPlane

variable (α : Scale A) (β : Scale B)

/-- Decode both parts and read them as a complex number, `alpha.symm re + i * beta.symm im`.
It is a bijection, with inverse `z |-> (alpha z.re, beta z.im)`; the two inverse laws hold by
unfolding `Fit.plane`. -/
def decode : ComplexPlane α β ≃ ℂ where
  toFun z := Fit.plane α β (z.re, z.im)
  invFun z := ⟨α z.re, β z.im⟩
  left_inv z := by simp [Fit.plane]
  right_inv z := by simp [Fit.plane]

-- The field structure is copied from the complex numbers along `decode`.
instance : Field (ComplexPlane α β) := (decode α β).field

/-- The ring isomorphism between the generated plane and the complex numbers. -/
def ringIso : ComplexPlane α β ≃+* ℂ := (decode α β).ringEquiv

/-- Inclusion of `Number alpha` as the real axis: take the number as a real (`ringIso`), then as
a complex number with imaginary part 0, then encode it in the plane. A ring homomorphism,
being a composite of ring homomorphisms. -/
def embed : Number α →+* ComplexPlane α β :=
  (ringIso α β).symm.toRingHom.comp
    (Complex.ofRealHom.comp (Number.ringIso α).toRingHom)

/-- The real axis embedding is injective because it is a unital ring homomorphism between
fields, and in particular its codomain is nontrivial. -/
theorem embed_injective : Function.Injective (embed α β) := (embed α β).injective

/-- The real part of the embedded number is the number itself. -/
@[simp] theorem embed_re (x : Number α) : (embed α β x).re = x.val :=
  α.apply_symm_apply x.val

/-- The imaginary part of an embedded number is the zero `beta 0` of the second arithmetic. -/
@[simp] theorem embed_im (x : Number α) : (embed α β x).im = β 0 := rfl

/-- The imaginary unit: coordinate 0 on the real axis, coordinate 1 on the imaginary axis. -/
def I : ComplexPlane α β := ⟨α 0, β 1⟩

/-- Under the isomorphism with the complex numbers, `I` is the number `i`. -/
@[simp] theorem ringIso_I : ringIso α β (I α β) = Complex.I := by
  -- Unfold the isomorphism at `(alpha 0, beta 1)`: its decoded coordinates are `(0, 1)`, which is
  -- the complex number `i`.
  change Fit.plane α β (α 0, β 1) = Complex.I
  simp [Fit.plane]
  rfl

/-- `I^2 = -1`, because `ringIso` is injective and `i^2 = -1` in the complex numbers. -/
@[simp] theorem I_sq : (I α β)^2 = -1 := by
  -- Apply the injective ring isomorphism to both sides; the image of `I^2` is `i^2 = -1`.
  apply (ringIso α β).injective
  rw [map_pow, ringIso_I, Complex.I_sq, map_neg, map_one]

/-- `-I` also squares to `-1`, since `(-x)^2 = x^2`. -/
theorem neg_I_sq : (-I α β)^2 = -1 := by rw [neg_sq, I_sq]

-- The scales are now implicit, being determined by the type of `z`.
variable {α β}

/-- The real part of `0` is the zero `alpha 0` of the real-axis arithmetic. -/
@[simp] theorem zero_re : (0 : ComplexPlane α β).re = α 0 := rfl
/-- The imaginary part of `0` is the zero `beta 0` of the imaginary-axis arithmetic. -/
@[simp] theorem zero_im : (0 : ComplexPlane α β).im = β 0 := rfl
/-- The real part of `1` is the unit `alpha 1` of the real-axis arithmetic. -/
@[simp] theorem one_re : (1 : ComplexPlane α β).re = α 1 := rfl
/-- The imaginary part of `1` is the zero `beta 0`: the number 1 is real. -/
@[simp] theorem one_im : (1 : ComplexPlane α β).im = β 0 := rfl

/-- Addition acts on real parts by generated addition in `A`. -/
@[simp] theorem add_re (z w : ComplexPlane α β) : (z + w).re = add α z.re w.re := rfl
/-- Addition acts on imaginary parts by generated addition in `B`. -/
@[simp] theorem add_im (z w : ComplexPlane α β) : (z + w).im = add β z.im w.im := rfl

/-- The real part of a product is `alpha (a c - b d)`, where `a, b` are the decoded real and
imaginary parts of `z` and `c, d` those of `w`: the real part of the complex product. -/
theorem mul_re (z w : ComplexPlane α β) :
    (z * w).re = α (α.symm z.re * α.symm w.re - β.symm z.im * β.symm w.im) := rfl

/-- The imaginary part of a product is `beta (a d + b c)`, in the same notation: the imaginary
part of the complex product. -/
theorem mul_im (z w : ComplexPlane α β) :
    (z * w).im = β (α.symm z.re * β.symm w.im + β.symm z.im * α.symm w.re) := rfl

/-- The generated modulus: the Euclidean norm of the decoded complex number, encoded in `B`. -/
def modulus (z : ComplexPlane α β) : B := β ‖ringIso α β z‖

/-- The decoded modulus is the norm of the corresponding complex number. -/
@[simp] theorem modulus_eq (z : ComplexPlane α β) :
    β.symm z.modulus = ‖ringIso α β z‖ := β.symm_apply_apply _

/-- The generated modulus is `beta (sqrt (a^2 + b^2))` for the decoded parts `a, b`: the
Pythagorean formula. The norm of a complex number is the square root of `normSq`. -/
theorem modulus_formula (z : ComplexPlane α β) :
    z.modulus = β (Real.sqrt ((α.symm z.re)^2 + (β.symm z.im)^2)) := by
  rw [modulus, Complex.norm_def, Complex.normSq_apply, sq, sq]
  rfl

/-- The modulus of `z` is the generated Euclidean distance (`Fit.distance`) from the point
`(z.re, z.im)` to the origin `(alpha 0, beta 0)`. -/
theorem modulus_distance (z : ComplexPlane α β) :
    z.modulus = Fit.distance α β (z.re, z.im) (α 0, β 0) := by
  simp [modulus_formula, Fit.distance_formula]

/-- The modulus of a difference is the generated distance between the two points. -/
theorem modulus_sub (z w : ComplexPlane α β) :
    (z - w).modulus = Fit.distance α β (z.re, z.im) (w.re, w.im) := by
  rw [modulus, map_sub, Fit.distance, dist_eq_norm]
  rfl

/-- The modulus is the zero `beta 0` exactly at the zero of the plane (the norm of a complex
number vanishes only at 0). -/
theorem modulus_eq_zero_iff (z : ComplexPlane α β) : z.modulus = β 0 ↔ z = 0 := by
  simp [modulus]

/-- The modulus is multiplicative: the modulus of a product is the generated product of the
moduli (`|z w| = |z| |w|` for complex numbers). -/
theorem modulus_mul (z w : ComplexPlane α β) :
    (z * w).modulus = mul β z.modulus w.modulus := by
  rw [mul, modulus_eq, modulus_eq, modulus, map_mul, norm_mul]

/-- Triangle inequality, on decoded values: the decoded modulus of `z + w` is at most the decoded
value of the generated sum of the moduli. It is the triangle inequality for the complex
numbers, `||u + v|| <= ||u|| + ||v||`. -/
theorem modulus_triangle (z w : ComplexPlane α β) :
    β.symm (z + w).modulus ≤ β.symm (add β z.modulus w.modulus) := by
  rw [add, β.symm_apply_apply, modulus_eq, modulus_eq, modulus_eq, map_add]
  exact norm_add_le _ _

/-- The modulus of `I` is the unit `beta 1`: the complex number `i` has norm 1. -/
theorem modulus_I : (I α β).modulus = β 1 := by rw [modulus, ringIso_I, Complex.norm_I]

-- Concrete formulas when the real axis is classical and the imaginary axis is geometric.
section Exponential

/-- Addition in the classical-geometric plane: the real parts add and the imaginary parts (as
positive reals) multiply, because geometric addition is ordinary multiplication (`geo_add`). -/
theorem exponential_add (z w : ComplexPlane classical geometric) :
    ((z + w).re, (z + w).im.val) = (z.re + w.re, z.im.val * w.im.val) := by
  rw [add_re, add_im, geo_add]
  rfl

/-- Multiplication in the classical-geometric plane, in terms of ordinary real numbers. With
`z = (x, y)` and `w = (u, v)`, `y` and `v` positive (the imaginary parts), the real part is
`x u - log y * log v` and the imaginary part is `v^x * y^u`. The imaginary part is
`exp (x * log v + log y * u)`, the encoded imaginary part of the complex product, and
`exp (r * log p) = p^r` for positive `p`. -/
theorem exponential_mul (z w : ComplexPlane classical geometric) :
    ((z * w).re, (z * w).im.val) =
      (z.re * w.re - Real.log z.im.val * Real.log w.im.val,
       w.im.val ^ z.re * z.im.val ^ w.re) := by
  -- Unfold both parts of the product, then write each real power `p^r` as `exp (r * log p)`
  -- (`rpow_def_of_pos`, valid for positive base). The two `exp`s combine into one by `exp_add`;
  -- the factors `log w * z.re` are reordered by `mul_comm` so both sides have the same form.
  rw [mul_re, mul_im, Real.rpow_def_of_pos w.im.property, Real.rpow_def_of_pos z.im.property,
    ← Real.exp_add, mul_comm (Real.log w.im.val) z.re]
  rfl

end Exponential

-- Concrete formulas when both axes are geometric.
section Bigeometric

/-- Addition in the bigeometric plane: both parts, as positive reals, multiply. -/
theorem bigeometric_add (z w : ComplexPlane geometric geometric) :
    ((z + w).re.val, (z + w).im.val) =
      (z.re.val * w.re.val, z.im.val * w.im.val) := by
  rw [add_re, add_im, geo_add, geo_add]

/-- Multiplication in the bigeometric plane, in terms of ordinary positive reals. With
`z = (x, y)` and `w = (u, v)`, the real part is `x^(log u) / y^(log v)` and the imaginary part
is `x^(log v) * y^(log u)`: these are `exp (log x log u - log y log v)` and
`exp (log x log v + log y log u)`, the encoded parts of the complex product. -/
theorem bigeometric_mul (z w : ComplexPlane geometric geometric) :
    ((z * w).re.val, (z * w).im.val) =
      (z.re.val ^ Real.log w.re.val / z.im.val ^ Real.log w.im.val,
       z.re.val ^ Real.log w.im.val * z.im.val ^ Real.log w.re.val) := by
  -- Unfold the product, rewrite each power as `exp (r * log p)`, and merge the exponentials: a
  -- quotient of exponentials is `exp` of a difference (`exp_sub`), a product is `exp` of a sum
  -- (`exp_add`). Both sides are then the same `exp` of the same real expression.
  rw [mul_re, mul_im, Real.rpow_def_of_pos z.re.property, Real.rpow_def_of_pos z.im.property,
      Real.rpow_def_of_pos z.re.property, Real.rpow_def_of_pos z.im.property,
      ← Real.exp_sub, ← Real.exp_add]
  rfl

end Bigeometric

end ComplexPlane
end GK
