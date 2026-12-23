import GKRelatives.AD

/-!
# Synthetic first-order calculus via generalized elements

Fix a commutative base ring R. A stage is a commutative R-algebra A
in the same universe. The line at A is A, and the infinitesimal disk at A
consists of the square-zero elements of A. A map must commute with every
change of stage. This restriction makes the Kock–Lawvere property a theorem
of ordinary Lean via the universal property of the dual numbers.

The line maps in this algebraic model are exactly polynomial laws in one
variable. This file treats first-order algebraic infinitesimals. It does
not construct a smooth topos, a model containing arbitrary smooth real
functions, or a classical nonzero infinitesimal real number.

A dual number has a value and a coefficient of a formal element
whose square is zero. A change of stage sends that element to any
chosen square-zero element. Naturality says that applying a map
before this change gives the same answer as applying it afterwards.
Thus a single evaluation determines a natural map on the disk.

Compare [Kock2014], Theorem 3 and Example 1, for the dual-number and
polynomial descriptions in a category of functors on finitely
presented algebras. We work directly with families on all stages
in the chosen universe and specialize the generic element by hand.
[Kock2006], I.1, Exercise 1.1, credits Schanuel for the obstruction for
arbitrary functions. We use his indicator. See I.2, Theorem 2.2, for the rules.
Brasca and Clemente, Synthetic differential geometry in Lean (2026),
doi:10.46298/afm.17855, Lemma 3.1, also formalize the classical obstruction.
Here naturality restricts the maps and the derivative rules use polynomials.

References
* [Kock2014] Anders Kock, "Duality for generic algebras", arXiv, 2014, arXiv:1412.6660.
* [Kock2006] Anders Kock, "Synthetic Differential Geometry", 2nd ed., Cambridge University Press, 2006,
  ISBN:9780521687386.
-/

noncomputable section
open TrivSqZeroExt Polynomial
namespace GK.Synthetic
universe u

/-- D(A) = {d ∈ A | d² = 0}. -/
def Disk (A : Type u) [CommRing A] := {d : A // d * d = 0}

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

namespace Disk

/-- Zero supplies a base point at every stage. -/
def origin (A : Type u) [CommRing A] : Disk A := ⟨0, zero_mul _⟩

/-- The formal element of the dual numbers is the test input from which other disk points are obtained.
-/
def generic (R : Type u) [CommRing R] : Disk (DualNumber R) :=
  ⟨DualNumber.eps, DualNumber.eps_mul_eps⟩

/-- Its second component is one, hence it cannot vanish over a nontrivial ring. -/
theorem nonzero_generic (R : Type u) [CommRing R] [Nontrivial R] :
    (generic R).val ≠ 0 := by
  intro h
  have e := congrArg TrivSqZeroExt.snd h
  exact one_ne_zero (show (1:R) = 0 from e)

variable [Algebra R A] [Algebra R B]

/-- An algebra map carries square-zero elements to square-zero elements by preserving products and zero.
-/
def map (f : A →ₐ[R] B) (d : Disk A) : Disk B :=
  ⟨f d.val, by rw [← map_mul, d.property, map_zero]⟩

/-- The unique R-algebra homomorphism carrying ε to d. -/
def specialize (R : Type u) [CommRing R] [Algebra R A] (d : Disk A) :
    DualNumber R →ₐ[R] A :=
  DualNumber.lift ⟨(Algebra.ofId R A, d.val), d.property, fun _ => Commute.all _ _⟩

/-- Specialization preserves the two coefficients via the scalar map and replaces the formal element by
    d. -/
theorem specialize_apply (d : Disk A) (z : DualNumber R) :
    specialize R d z = algebraMap R A z.fst + algebraMap R A z.snd * d.val := rfl

/-- The formal generator has coefficients zero and one, so its image is exactly the chosen element. -/
@[simp] theorem specialize_eps (d : Disk A) :
    specialize R d DualNumber.eps = d.val := by
  rw [specialize_apply, DualNumber.fst_eps, DualNumber.snd_eps, map_zero, map_one, one_mul, zero_add]

/-- At the level of disk points, specialization takes the generic point to any chosen one. -/
@[simp] theorem map_generic (d : Disk A) :
    map (specialize R d) (generic R) = d := by
  apply Subtype.ext
  exact specialize_eps d

/-- An algebra map out of the dual numbers is fixed by the image of the generator. -/
theorem specialize_unique (d : Disk A) (f : DualNumber R →ₐ[R] A)
    (h : f DualNumber.eps = d.val) : f = specialize R d :=
  DualNumber.algHom_ext (h.trans (specialize_eps d).symm)

end Disk

/-- Maps D → line, natural in every commutative R-algebra. -/
structure DiskMap (R : Type u) [CommRing R] where
  app : ∀ (A : Type u) [CommRing A] [Algebra R A], Disk A → A
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (d : Disk A), f (app A d) = app B (Disk.map f d)

namespace DiskMap

/-- Two coefficients obtained by evaluating at the generic infinitesimal. -/
def jet (F : DiskMap R) : DualNumber R := F.app _ (Disk.generic R)

/-- Read a dual number as an affine rule at every stage. Scalar maps preserve both coefficients. -/
def affine (p : DualNumber R) : DiskMap R where
  app A _ _ d := algebraMap R A p.fst + algebraMap R A p.snd * d.val
  natural := by
    intro A B _ _ _ _ f d
    rw [map_add, map_mul, f.commutes, f.commutes]
    rfl

/-- Evaluation at d adds the constant coefficient to the slope times d. -/
@[simp] theorem affine_app (p : DualNumber R) [Algebra R A] (d : Disk A) :
    (affine p).app A d = algebraMap R A p.fst + algebraMap R A p.snd * d.val := rfl

/-- Naturality under specialization transports the generic value and hence gives the affine formula. -/
theorem expansion (F : DiskMap R) [Algebra R A] (d : Disk A) :
    F.app A d = algebraMap R A F.jet.fst + algebraMap R A F.jet.snd * d.val := by
  have h := F.natural (Disk.specialize R d) (Disk.generic R)
  rw [Disk.map_generic] at h
  exact h.symm

/-- Testing an affine rule at the generator returns the original dual number. -/
@[simp] theorem jet_affine (p : DualNumber R) : (affine p).jet = p := by
  -- Both coefficients enter by the scalar inclusion. The generic element records the second one.
  rw [jet, affine_app, algebraMap_eq_inl]
  change inl p.fst + inl p.snd * (DualNumber.eps : DualNumber R) = p
  rw [← AD.seed_eq]
  rfl

/-- Rebuilding a natural map from its two coefficients recovers it at every stage. -/
@[simp] theorem affine_jet (F : DiskMap R) : affine F.jet = F := by
  -- Pointwise expansion gives equality of the function fields.
  have h : (affine F.jet).app = F.app := by
    funext A _ _ d
    exact (F.expansion d).symm
  -- Once the functions agree the naturality proofs add no further data.
  cases F
  unfold affine
  congr

/-- Natural maps out of the disk correspond exactly to pairs of coefficients packaged as dual numbers.
-/
def jetEquiv (R : Type u) [CommRing R] : DiskMap R ≃ DualNumber R where
  toFun := jet
  invFun := affine
  left_inv := affine_jet
  right_inv := jet_affine

/-- Evaluation at zero extracts the constant term, leaving only the slope to determine. -/
theorem at_origin (F : DiskMap R) : F.app R (Disk.origin R) = F.jet.fst := by
  rw [F.expansion]
  change F.jet.fst + F.jet.snd * 0 = _
  rw [mul_zero, add_zero]

/-- Kock–Lawvere at an arbitrary base R. Both coefficients are unique. -/
theorem kockLawvere (F : DiskMap R) :
    ∃! p : DualNumber R, ∀ (A : Type u) [CommRing A] [Algebra R A] (d : Disk A),
      F.app A d = algebraMap R A p.fst + algebraMap R A p.snd * d.val := by
  -- The evaluation at the generic point works at all stages by naturality.
  refine ⟨F.jet, fun _ _ _ d => F.expansion d, ?_⟩
  intro p hp
  -- Testing any other proposed pair on that very point recovers both coefficients at once.
  have h : F.jet = (affine p).jet := hp (DualNumber R) (Disk.generic R)
  exact (h.trans (jet_affine p)).symm

/-- With the constant term fixed by evaluation at zero, the slope alone is unique. -/
theorem unique_slope (F : DiskMap R) :
    ∃! b : R, ∀ (A : Type u) [CommRing A] [Algebra R A] (d : Disk A),
      F.app A d = algebraMap R A (F.app R (Disk.origin R)) + algebraMap R A b * d.val := by
  -- Replace the prescribed intercept by the constant coefficient of the generic value.
  rw [at_origin]
  refine ⟨F.jet.snd, fun _ _ _ d => F.expansion d, ?_⟩
  intro b hb
  -- At the generic point the second component distinguishes any competing slope.
  have h : F.jet = (affine (AD.seed F.jet.fst b)).jet := hb (DualNumber R) (Disk.generic R)
  rw [jet_affine] at h
  exact congrArg TrivSqZeroExt.snd h.symm

end DiskMap

/-- Why a statement about all set-theoretic maps fails in classical logic.
The indicator of the complement of zero already forces every d to vanish.
Then the constant map has more than one slope. -/
theorem unrestricted_KL_false (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (∀ f : Disk R → R, ∃! b : R, ∀ d : Disk R,
      f d = f (Disk.origin R) + b * d.val) := by
  classical
  intro h
  -- Use the indicator of nonzero points as in [Kock2006], I.1, Exercise 1.1.
  let f : Disk R → R := fun d => if d.val = 0 then 0 else 1
  obtain ⟨b, hb, _⟩ := h f
  have hz (d : Disk R) : d.val = 0 := by
    by_contra hd
    -- At a nonzero point the supposed linear part must give one.
    have he : (1:R) = b * d.val := by
      simpa [f, hd, Disk.origin] using hb d
    -- Multiply by that point. Its square vanishes, forcing the point to vanish as well.
    have he' := congrArg (fun t : R => t * d.val) he
    change 1 * d.val = b * d.val * d.val at he'
    rw [one_mul, mul_assoc, d.property, mul_zero] at he'
    exact hd he'
  -- Now every disk point is zero. The constant zero map admits both zero and one as slopes.
  have hc := h (fun _ => 0)
  apply (zero_ne_one : (0:R) ≠ 1)
  exact hc.unique (by intro d; simp) (by intro d; simp [hz d])


/-- Natural endomorphisms of the line over R. No expression language is assumed. -/
structure LineMap (R : Type u) [CommRing R] where
  app : ∀ (A : Type u) [CommRing A] [Algebra R A], A → A
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : A), f (app A x) = app B (f x)

namespace LineMap

/-- Polynomial evaluation commutes with changes of algebra, so it gives a natural line map. -/
def ofPoly (p : Polynomial R) : LineMap R where
  app _ _ _ x := Polynomial.aeval x p
  natural := fun f x => (Polynomial.aeval_algHom_apply f x p).symm

/-- Evaluation at the generic line element extracts a polynomial. -/
def toPoly (F : LineMap R) : Polynomial R := F.app _ Polynomial.X

/-- A polynomial line map evaluates its scalar-extended polynomial at the chosen input. -/
@[simp] theorem ofPoly_app (p : Polynomial R) [Algebra R A] (x : A) :
    (ofPoly p).app A x = Polynomial.aeval x p := rfl

/-- Specialize the universal variable to x. Naturality then reconstructs the value of any line map. -/
theorem eval_poly (F : LineMap R) [Algebra R A] (x : A) :
    Polynomial.aeval x F.toPoly = F.app A x := by
  unfold toPoly
  rw [F.natural (Polynomial.aeval x), Polynomial.aeval_X]

/-- Polynomial reconstruction agrees with the original family on each algebra and each input. -/
@[simp] theorem ofPoly_toPoly (F : LineMap R) : ofPoly F.toPoly = F := by
  -- The evaluation identity identifies the two actions.
  have h : (ofPoly F.toPoly).app = F.app := by
    funext A _ _ x
    exact F.eval_poly x
  -- The remaining fields certify naturality and do not affect equality.
  cases F
  unfold ofPoly
  congr

/-- Evaluating a polynomial at its own indeterminate fixes the polynomial. -/
@[simp] theorem toPoly_ofPoly (p : Polynomial R) : (ofPoly p).toPoly = p :=
  Polynomial.aeval_X_left_apply p

/-- The two reconstruction laws identify natural line maps with polynomials over the base. -/
def polyEquiv (R : Type u) [CommRing R] : LineMap R ≃ Polynomial R where
  toFun := toPoly
  invFun := ofPoly
  left_inv := ofPoly_toPoly
  right_inv := toPoly_ofPoly

/-- To check equality of line maps it suffices to compare their values on the generic variable. -/
theorem toPoly_injective : Function.Injective (toPoly (R := R)) := (polyEquiv R).injective

instance : Add (LineMap R) where
  add F G := {
    app := fun A _ _ x => F.app A x + G.app A x
    natural := fun f x => by rw [map_add, F.natural f, G.natural f] }

instance : Mul (LineMap R) where
  mul F G := {
    app := fun A _ _ x => F.app A x * G.app A x
    natural := fun f x => by rw [map_mul, F.natural f, G.natural f] }

/-- Compose stage by stage. Each factor respects changes of algebra. -/
def comp (F G : LineMap R) : LineMap R where
  app A _ _ x := F.app A (G.app A x)
  natural := fun f x => by rw [F.natural f, G.natural f]

/-- Applying the composite feeds the value of the inner map into the outer one at the same stage. -/
@[simp] theorem comp_app (F G : LineMap R) [Algebra R A] (x : A) :
    (F.comp G).app A x = F.app A (G.app A x) := rfl

/-- Addition of natural line maps is pointwise. -/
@[simp] theorem add_app (F G : LineMap R) [Algebra R A] (x : A) :
    (F+G).app A x = F.app A x + G.app A x := rfl

/-- Multiplication of natural line maps is pointwise. -/
@[simp] theorem mul_app (F G : LineMap R) [Algebra R A] (x : A) :
    (F*G).app A x = F.app A x * G.app A x := rfl

/-- Substitution of representing polynomials represents composition, by evaluation at the generic
    variable. -/
@[simp] theorem toPoly_comp (F G : LineMap R) :
    (F.comp G).toPoly = F.toPoly.comp G.toPoly := by
  rw [← Polynomial.aeval_X_left_apply (F.toPoly.comp G.toPoly), Polynomial.aeval_comp,
    Polynomial.aeval_X_left_apply, F.eval_poly]
  rfl

/-- Evaluating a sum at the generic element adds the two representing polynomials. -/
@[simp] theorem toPoly_add (F G : LineMap R) : (F+G).toPoly = F.toPoly + G.toPoly := rfl
/-- Evaluating a product at the generic element multiplies the two representing polynomials. -/
@[simp] theorem toPoly_mul (F G : LineMap R) : (F*G).toPoly = F.toPoly * G.toPoly := rfl

/-- Differentiate the representing polynomial. The exact infinitesimal rule and
its uniqueness below characterize this operation without reference to polynomials. -/
def diff (F : LineMap R) : LineMap R := ofPoly F.toPoly.derivative

/-- Passing back to polynomials recovers the formal derivative. -/
@[simp] theorem toPoly_diff (F : LineMap R) : F.diff.toPoly = F.toPoly.derivative :=
  toPoly_ofPoly _

/-- Additivity follows by testing the maps on their representing polynomials. -/
theorem diff_add (F G : LineMap R) : (F + G).diff = F.diff + G.diff := by
  apply toPoly_injective
  simp

/-- The formal polynomial product rule transfers to natural maps. -/
theorem diff_mul (F G : LineMap R) : (F * G).diff = F.diff * G + F * G.diff := by
  apply toPoly_injective
  simp [Polynomial.derivative_mul]

/-- Polynomial substitution turns the formal chain rule into the chain rule for natural maps. -/
theorem diff_comp (F G : LineMap R) : (F.comp G).diff = (F.diff.comp G) * G.diff := by
  apply toPoly_injective
  simp [Polynomial.derivative_comp, mul_comm]

/-- Constant polynomials give natural maps with derivative zero. -/
theorem diff_const (c : R) : (ofPoly (Polynomial.C c)).diff = ofPoly 0 := by
  simp [diff]

/-- The variable represents the identity, whose derivative is the constant one. -/
theorem diff_id (R : Type u) [CommRing R] :
    (ofPoly (R := R) Polynomial.X).diff = ofPoly 1 := by
  simp [diff]

/-- Evaluation at a dual input commutes with extending coefficients to stage A. -/
theorem dual [Algebra R A] (F : LineMap R) (x v : A) :
    F.app (DualNumber A) (AD.seed x v) = AD.seed (F.app A x) (F.diff.app A x * v) := by
  -- The two coefficient maps from R into the dual numbers agree by compatibility of the scalar tower.
  have hmap : (algebraMap A (DualNumber A)).comp (algebraMap R A) =
      (RingHom.id (DualNumber A)).comp (algebraMap R (DualNumber A)) := by
    apply RingHom.ext
    intro r
    exact (IsScalarTower.algebraMap_apply R A (DualNumber A) r).symm
  -- Extend the polynomial to A so the dual-number evaluation rule over A applies.
  have h : Polynomial.aeval (AD.seed x v) F.toPoly =
      Polynomial.aeval (AD.seed x v) (F.toPoly.map (algebraMap R A)) :=
    Polynomial.map_aeval_eq_aeval_map hmap _ _
  -- Differentiation commutes with coefficient extension. Read off the value and the slope times v.
  rw [← F.eval_poly, h, AD.polynomial_seed, Polynomial.derivative_map, Polynomial.eval_map,
    Polynomial.eval_map, ← Polynomial.aeval_def, ← Polynomial.aeval_def, F.eval_poly]
  rfl

/-- Every first-order perturbation is a base change from a dual input. -/
theorem infinitesimal [Algebra R A] (F : LineMap R) (x : A) (d : Disk A) :
    F.app A (x + d.val) = F.app A x + F.diff.app A x * d.val := by
  -- Specialize the dual generator to d while leaving the coefficients in A fixed.
  let f : DualNumber A →ₐ[R] A :=
    DualNumber.lift ⟨(AlgHom.id R A, d.val), d.property, fun _ => Commute.all _ _⟩
  have hf (y v : A) : f (AD.seed y v) = y + v * d.val := rfl
  -- Apply naturality to the dual input with unit direction, then evaluate both sides.
  have h := F.natural f (AD.seed x 1)
  rw [F.dual, hf, hf, one_mul, mul_one] at h
  exact h.symm

/-- Requiring the expansion after every change of stage makes its slope unique,
even at a base with no nonzero square-zero elements. -/
theorem unique_increment [Algebra R A] (F : LineMap R) (x : A) :
    ∃! b : A, ∀ (B : Type u) [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (d : Disk B),
      F.app B (f x + d.val) = f (F.app A x) + f b * d.val := by
  refine ⟨F.diff.app A x, ?_, ?_⟩
  -- For existence, naturality transports the value and the derivative to the target stage.
  · intro B _ _ f d
    rw [F.natural f, F.diff.natural f, F.infinitesimal]
  · intro b hb
    -- To distinguish any two slopes, move to the dual algebra over A.
    let f := inlAlgHom R A A
    have ht (y c : A) : f y + f c * (Disk.generic A).val = AD.seed y c :=
      (AD.seed_eq y c).symm
    -- Adding the formal generator gives a dual input with unit direction.
    have hx : f x + (Disk.generic A).val = AD.seed x 1 := by
      simpa only [map_one, one_mul] using ht x 1
    -- The second component of the expansion recovers the proposed coefficient with no division.
    have he := hb (DualNumber A) f (Disk.generic A)
    rw [hx, ht, F.dual, mul_one] at he
    exact congrArg TrivSqZeroExt.snd he.symm

/-- Uniqueness at the level of natural line maps. -/
theorem unique_diff (F : LineMap R) :
    ∃! G : LineMap R, ∀ (A : Type u) [CommRing A] [Algebra R A] (x : A) (d : Disk A),
      F.app A (x + d.val) = F.app A x + G.app A x * d.val := by
  -- The derivative satisfies the exact expansion for every stage and point.
  refine ⟨F.diff, fun _ _ _ x d => F.infinitesimal x d, ?_⟩
  intro G hG
  apply toPoly_injective
  -- Show that each value of a competing natural map passes the test after arbitrary changes of stage.
  have hh (A : Type u) [CommRing A] [Algebra R A] (x : A) : G.app A x = F.diff.app A x := by
    apply (F.unique_increment x).unique
    · intro B _ _ f d
      -- Naturality moves the proposed expansion to the new stage.
      rw [F.natural f, G.natural f, hG]
    · intro B _ _ f d
      rw [F.natural f, F.diff.natural f, F.infinitesimal]
  -- Agreement at the universal variable determines the entire natural map.
  exact hh (Polynomial R) Polynomial.X

/-- Over the reals the coefficient from the algebraic construction is the ordinary polynomial
    derivative. -/
theorem hasDerivAt_real (F : LineMap ℝ) (x : ℝ) :
    HasDerivAt (F.app ℝ) (F.diff.app ℝ x) x := by
  have h : F.app ℝ = fun t => F.toPoly.eval t := funext fun t => (F.eval_poly t).symm
  rw [h]
  exact F.toPoly.hasDerivAt x

/-- Interpret the synthetic slope in any pair of generated coordinates. -/
theorem hasD_generated {X Y : Type*} (α : GK.Scale X) (β : GK.Scale Y)
    (F : LineMap ℝ) (x : X) :
    GK.HasD α β (GK.lift α β (F.app ℝ)) (β (F.diff.app ℝ (α.symm x))) x := by
  rw [GK.HasD, GK.coord_lift, Equiv.symm_apply_apply]
  exact F.hasDerivAt_real _

end LineMap

/-! ## Several variables and two independent infinitesimals

The maps below are natural scalar observables on a family of input coordinates.
Judging them on all stages allows arbitrary directions at an arbitrary A-point.
The mixed second derivative uses two commuting square-zero infinitesimals whose
product need not vanish.
-/

namespace Probe

variable [Algebra R A] [Algebra R B]

/-- Extend a map on coefficients by specifying the image of ε. -/
def atDisk (f : A →ₐ[R] B) (d : Disk B) : DualNumber A →ₐ[R] B :=
  DualNumber.lift ⟨(f, d.val), d.property, fun _ => Commute.all _ _⟩

/-- Apply the coefficient map to value and direction before inserting the chosen disk element. -/
theorem atDisk_seed (f : A →ₐ[R] B) (d : Disk B) (x y : A) :
    atDisk f d (AD.seed x y) = f x + f y * d.val := rfl

/-- Base change of the dual algebra. -/
def extend (f : A →ₐ[R] B) : DualNumber A →ₐ[R] DualNumber B :=
  atDisk ((inlAlgHom R B B).comp f) (Disk.generic B)

/-- Extending the coefficient map sends both components through it without mixing them. -/
theorem extend_seed (f : A →ₐ[R] B) (x y : A) :
    extend f (AD.seed x y) = AD.seed (f x) (f y) := (AD.seed_eq _ _).symm

/-- Identify two infinitesimal directions. -/
def merge (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    DualNumber (DualNumber A) →ₐ[R] DualNumber A :=
  atDisk (AlgHom.id R (DualNumber A)) (Disk.generic A)

/-- Setting the two formal directions equal adds the linear coefficients and kills their product. -/
theorem merge_apply (z : DualNumber (DualNumber A)) :
    (merge R A z).snd = z.fst.snd + z.snd.fst := by
  change (z.fst + z.snd * (DualNumber.eps : DualNumber A)).snd = _
  rw [snd_add, DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
    mul_zero, add_zero, mul_one]

/-- Exchange ε and δ in A[ε,δ]/(ε²,δ²). -/
def swap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    DualNumber (DualNumber A) →ₐ[R] DualNumber (DualNumber A) :=
  atDisk (R := R) (A := DualNumber A) (B := DualNumber (DualNumber A))
    (extend (R := R) (A := A) (B := DualNumber A) (inlAlgHom R A A))
    (Disk.map (R := R) (A := DualNumber A) (B := DualNumber (DualNumber A))
      (inlAlgHom R (DualNumber A) (DualNumber A)) (Disk.generic A))

/-- Swapping the two infinitesimals exchanges the linear coefficients and fixes the mixed one. -/
theorem swap_seed (x u v w : A) :
    swap R A (AD.seed (AD.seed x u) (AD.seed v w)) =
      AD.seed (AD.seed x v) (AD.seed u w) := by
  -- Write each input as a nested pair and specialize the inner and outer generators.
  rw [swap, atDisk_seed, extend_seed, extend_seed]
  change AD.seed (AD.seed x 0) (AD.seed u 0) +
    AD.seed (AD.seed v 0) (AD.seed w 0) * AD.seed (AD.seed 0 1) (AD.seed 0 0) = _
  have hz : AD.seed (0:A) 0 = 0 := rfl
  -- Multiplication by a generator retains just the terms without that generator. Compare all four
  -- coefficients.
  rw [AD.seed_mul, hz, mul_zero, zero_add, AD.seed_mul, AD.seed_mul]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp

/-- Every nested dual number is a pair of pairs, so the same exchange works on arbitrary inputs. -/
theorem swap_apply (z : DualNumber (DualNumber A)) :
    swap R A z = AD.seed (AD.seed z.fst.fst z.snd.fst) (AD.seed z.fst.snd z.snd.snd) :=
  swap_seed _ _ _ _

end Probe

/-- A natural scalar expression in the indexed family of coordinates ι. -/
structure Observable (R : Type u) [CommRing R] (ι : Type*) where
  app : ∀ (A : Type u) [CommRing A] [Algebra R A], (ι → A) → A
  natural : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : ι → A), f (app A x) = app B (fun i => f (x i))

namespace Observable
variable {ι κ : Type*} [Algebra R A] [Algebra R B]

/-- Directional first derivative by evaluation on dual numbers. -/
def tangent (F : Observable R ι) (x v : ι → A) : A :=
  (F.app (DualNumber A) (fun i => AD.seed (x i) (v i))).snd

/-- A dual evaluation stores the base value and the directional derivative in its two components. -/
theorem dual (F : Observable R ι) (x v : ι → A) :
    F.app (DualNumber A) (fun i => AD.seed (x i) (v i)) = AD.seed (F.app A x) (F.tangent x v) := by
  apply TrivSqZeroExt.ext
  · exact F.natural (fstHom R A A) (fun i => AD.seed (x i) (v i))
  · rfl

/-- Taking the tangent commutes with changing the stage in both the point and its direction. -/
theorem tangent_natural (F : Observable R ι) (f : A →ₐ[R] B) (x v : ι → A) :
    f (F.tangent x v) = F.tangent (fun i => f (x i)) (fun i => f (v i)) := by
  -- Extend the stage change to dual numbers and take second components of the naturality equation.
  have h := F.natural (Probe.extend f) (fun i => AD.seed (x i) (v i))
  rw [F.dual] at h
  simp only [Probe.extend_seed] at h
  exact congrArg TrivSqZeroExt.snd h

/-- Substitution of a square-zero step into the dual output gives the exact change in an observable. -/
theorem infinitesimal (F : Observable R ι) (x v : ι → A) (d : Disk A) :
    F.app A (fun i => x i + v i * d.val) = F.app A x + F.tangent x v * d.val := by
  have h := F.natural (Probe.atDisk (AlgHom.id R A) d) (fun i => AD.seed (x i) (v i))
  rw [F.dual] at h
  exact h.symm

/-- Scaling the direction scales the tangent by the same stage scalar. -/
theorem tangent_smul (F : Observable R ι) (x v : ι → A) (a : A) :
    F.tangent x (a • v) = a * F.tangent x v := by
  -- Send the generator to a times itself. This still has square zero.
  let d : Disk (DualNumber A) := ⟨inr a, inr_mul_inr _ _ _⟩
  let f := Probe.atDisk (inlAlgHom R A A) d
  have hf (p q : A) : f (AD.seed p q) = AD.seed p (a * q) := by
    change inl p + inl q * (inr a : DualNumber A) = _
    -- The map fixes the base coefficient and multiplies only the linear one.
    apply TrivSqZeroExt.ext
    · simp
    · rw [snd_add, DualNumber.snd_mul]
      simp [mul_comm]
  -- Apply naturality and extract the changed linear coefficient.
  have h := F.natural f (fun i => AD.seed (x i) (v i))
  rw [F.dual] at h
  simp only [hf] at h
  exact congrArg TrivSqZeroExt.snd h.symm

/-- A single second-order evaluation contains both first partials and the mixed term. -/
def twoJet (F : Observable R ι) (x v w : ι → A) : DualNumber (DualNumber A) :=
  F.app _ (fun i => AD.seed (AD.seed (x i) (v i)) (AD.seed (w i) 0))

/-- Projecting away the outer infinitesimal leaves the evaluation with just the first direction. -/
theorem first_jet (F : Observable R ι) (x v w : ι → A) :
    (F.twoJet x v w).fst = AD.seed (F.app A x) (F.tangent x v) := by
  rw [← F.dual]
  exact F.natural (fstHom R (DualNumber A) (DualNumber A))
    (fun i => AD.seed (AD.seed (x i) (v i)) (AD.seed (w i) 0))

/-- Naturality under the exchange map swaps the two directions in the evaluation. -/
theorem swap_jet (F : Observable R ι) (x v w : ι → A) :
    Probe.swap R A (F.twoJet x v w) = F.twoJet x w v := by
  have h := F.natural (A := DualNumber (DualNumber A)) (B := DualNumber (DualNumber A))
    (Probe.swap R A) (fun i => AD.seed (AD.seed (x i) (v i)) (AD.seed (w i) 0))
  simp only [Probe.swap_seed] at h
  exact h

/-- Merging two infinitesimals adds the directions in the input and the linear terms in the output. -/
theorem tangent_add (F : Observable R ι) (x v w : ι → A) :
    F.tangent x (v + w) = F.tangent x v + F.tangent x w := by
  -- Compute the effect of the merge separately on each input coordinate.
  have h (i : ι) :
      Probe.merge R A (AD.seed (AD.seed (x i) (v i)) (AD.seed (w i) 0)) =
        AD.seed (x i) (v i + w i) := by
    -- The base point is unchanged. The common generator collects the sum of the two directions.
    apply TrivSqZeroExt.ext
    · change (AD.seed (x i) (v i) + AD.seed (w i) 0 *
        (DualNumber.eps : DualNumber A)).fst = _
      simp
    · rw [Probe.merge_apply]
      rfl
  -- Naturality gives the output of the merged evaluation as a single tangent in the sum direction.
  have hh : Probe.merge R A (F.twoJet x v w) = AD.seed (F.app A x) (F.tangent x (v+w)) := by
    have h' := F.natural (A := DualNumber (DualNumber A)) (B := DualNumber A)
      (Probe.merge R A) (fun i => AD.seed (AD.seed (x i) (v i)) (AD.seed (w i) 0))
    simp only [h] at h'
    exact h'.trans (F.dual x (v+w))
  -- Swap the two directions before projecting to read the coefficient of the second direction.
  have hw : (F.twoJet x v w).snd.fst = F.tangent x w := by
    have h' := F.first_jet x w v
    rw [← F.swap_jet, Probe.swap_apply] at h'
    exact congrArg TrivSqZeroExt.snd h'
  -- The linear coefficient after merging is the sum of the two original coefficients.
  have h' := congrArg TrivSqZeroExt.snd hh
  rw [Probe.merge_apply, hw, F.first_jet] at h'
  exact h'.symm

/-- The differential is A-linear in the direction. -/
def differential (F : Observable R ι) (x : ι → A) : (ι → A) →ₗ[A] A where
  toFun := F.tangent x
  map_add' := F.tangent_add x
  map_smul' := fun a v => F.tangent_smul x v a

/-- Mixed derivative in two constant directions, obtained by another tangent pass. -/
def mixed (F : Observable R ι) (x v w : ι → A) : A :=
  (F.tangent (fun i => AD.seed (x i) (v i)) (fun i => AD.seed (w i) 0)).snd

/-- The mixed coefficient is symmetric because it is fixed under exchange of the two generators. -/
theorem mixed_symmetric (F : Observable R ι) (x v w : ι → A) :
    F.mixed x v w = F.mixed x w v := by
  -- Compare the last component before and after the direction swap.
  have h := F.swap_jet x v w
  rw [Probe.swap_apply] at h
  have hh := congrArg (fun z : DualNumber (DualNumber A) => z.snd.snd) h
  exact hh

/-- Feed a family of scalar observables to an outer observable at each stage. -/
def subst (G : Observable R κ) (F : κ → Observable R ι) : Observable R ι where
  app A _ _ x := G.app A (fun i => (F i).app A x)
  natural := by
    intro A B _ _ _ _ f x
    rw [G.natural]
    simp only [Observable.natural]

/-- Dual evaluation of the inner family gives the point and direction for the outer tangent. -/
theorem chain (G : Observable R κ) (F : κ → Observable R ι) (x v : ι → A) :
    (G.subst F).tangent x v =
      G.tangent (fun i => (F i).app A x) (fun i => (F i).tangent x v) := by
  -- Expand the composite at the dual inputs, then read the outer linear coefficient.
  change (G.app (DualNumber A) (fun i =>
    (F i).app (DualNumber A) (fun j => AD.seed (x j) (v j)))).snd = _
  simp only [Observable.dual]
  rfl

end Observable
end GK.Synthetic
