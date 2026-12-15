import GrossmanKatz
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Certified automatic differentiation

The inputs are real coordinates. A variable index type permits arbitrary arity.
Forward evaluation uses Mathlib's dual numbers. Reverse evaluation constructs a
pullback together with the primal value. For each finite input type the two modes
are adjoint, and agree with the Fréchet derivative on the admissible domain.
At the scale interface the same code computes derivatives for any two GK scales.

These evaluators describe exact real arithmetic. No floating-point or complexity
bound is assumed. A primitive can carry a restricted domain.
-/

noncomputable section
open TrivSqZeroExt
namespace GK.AD

/-- Dual number with real part x and infinitesimal coefficient v. -/
def seed {R : Type*} (x v : R) : DualNumber R := (x, v)

@[simp] theorem seed_fst {R : Type*} (x v : R) : (seed x v).fst = x := rfl
@[simp] theorem seed_snd {R : Type*} (x v : R) : (seed x v).snd = v := rfl

theorem seed_mul {R : Type*} [CommRing R] (x u y v : R) :
    seed x u * seed y v = seed (x*y) (x*v + u*y) := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul]; rfl
  · rw [DualNumber.snd_mul]; rfl

theorem seed_eq {R : Type*} [CommRing R] (x v : R) :
    seed x v = inl x + inl v * (DualNumber.eps : DualNumber R) := by
  apply TrivSqZeroExt.ext
  · simp
  · rw [snd_add, DualNumber.snd_mul]
    simp

/-- Exact evaluation of any polynomial at a dual input, over any commutative ring. -/
theorem polynomial_seed {R : Type*} [CommRing R] (p : Polynomial R) (x v : R) :
    Polynomial.aeval (seed x v) p = seed (p.eval x) (p.derivative.eval x * v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, Polynomial.eval_add, map_add, Polynomial.eval_add, add_mul]
    apply TrivSqZeroExt.ext <;> simp
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial, algebraMap_eq_inl]
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul, snd_pow]
      simp [nsmul_eq_mul, Nat.pred_eq_sub_one, mul_assoc]

theorem polynomial_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (Polynomial.aeval (seed x 1) p).snd x := by
  rw [polynomial_seed, seed_snd, mul_one]
  exact p.hasDerivAt x

/-- Every extra elementary operation comes with a domain and a local derivative proof. -/
structure Prim where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  dom : ℝ → Prop
  cert : ∀ x, dom x → HasDerivAt val (slope x) x

namespace Prim

def exp : Prim := ⟨Real.exp, Real.exp, fun _ => True, fun x _ => Real.hasDerivAt_exp x⟩
def sin : Prim := ⟨Real.sin, Real.cos, fun _ => True, fun x _ => Real.hasDerivAt_sin x⟩
def cos : Prim :=
  ⟨Real.cos, fun x => -Real.sin x, fun _ => True, fun x _ => Real.hasDerivAt_cos x⟩
def pow (n : ℕ) : Prim :=
  ⟨fun x => x^n, fun x => n * x^(n-1), fun _ => True, fun x _ => hasDerivAt_pow n x⟩
def inv : Prim :=
  ⟨fun x => x⁻¹, fun x => -(x^2)⁻¹, fun x => x ≠ 0, fun _ h => hasDerivAt_inv h⟩

/-- Real log restricted to the positive axis for multiplicative applications. -/
def log : Prim :=
  ⟨Real.log, fun x => x⁻¹, fun x => 0 < x, fun _ h => Real.hasDerivAt_log h.ne'⟩

def polynomial (p : Polynomial ℝ) : Prim :=
  ⟨fun x => p.eval x, fun x => p.derivative.eval x, fun _ => True, fun x _ => p.hasDerivAt x⟩

def dual (p : Prim) (z : DualNumber ℝ) : DualNumber ℝ :=
  seed (p.val z.fst) (p.slope z.fst * z.snd)

theorem polynomial_dual (p : Polynomial ℝ) (x v : ℝ) :
    (polynomial p).dual (seed x v) = Polynomial.aeval (seed x v) p := by
  rw [polynomial_seed]
  rfl

end Prim

/-- Expression trees with constants, coordinate projections and elementary operations. -/
inductive Expr (ι : Type*) where
  | var (i : ι)
  | const (c : ℝ)
  | plus (e f : Expr ι)
  | times (e f : Expr ι)
  | apply (p : Prim) (e : Expr ι)

namespace Expr
variable {ι : Type*}

def eval : Expr ι → (ι → ℝ) → ℝ
  | var i, x => x i
  | const c, _ => c
  | plus e f, x => e.eval x + f.eval x
  | times e f, x => e.eval x * f.eval x
  | apply p e, x => p.val (e.eval x)

/-- Local guards at the actual intermediate values. -/
def Valid : Expr ι → (ι → ℝ) → Prop
  | var _, _ | const _, _ => True
  | plus e f, x | times e f, x => e.Valid x ∧ f.Valid x
  | apply p e, x => e.Valid x ∧ p.dom (e.eval x)

/-- Forward mode on actual dual numbers. -/
def run : Expr ι → (ι → DualNumber ℝ) → DualNumber ℝ
  | var i, z => z i
  | const c, _ => seed c 0
  | plus e f, z => e.run z + f.run z
  | times e f, z => e.run z * f.run z
  | apply p e, z => p.dual (e.run z)

/-- Jacobian-vector product at x in direction v. -/
def jvp (e : Expr ι) (x v : ι → ℝ) : ℝ := (e.run (fun i => seed (x i) (v i))).snd

@[simp] theorem run_primal (e : Expr ι) (z : ι → DualNumber ℝ) :
    (e.run z).fst = e.eval (fun i => (z i).fst) := by
  induction e <;> simp_all [eval, run, Prim.dual]

@[simp] theorem jvp_var (i : ι) (x v : ι → ℝ) : (var i).jvp x v = v i := rfl
@[simp] theorem jvp_const (c : ℝ) (x v : ι → ℝ) : (const c).jvp x v = 0 := rfl
@[simp] theorem jvp_plus (e f : Expr ι) (x v : ι → ℝ) :
    (plus e f).jvp x v = e.jvp x v + f.jvp x v := rfl

@[simp] theorem jvp_times (e f : Expr ι) (x v : ι → ℝ) :
    (times e f).jvp x v = e.jvp x v * f.eval x + e.eval x * f.jvp x v := by
  unfold jvp
  rw [run, DualNumber.snd_mul, add_comm, run_primal, run_primal]
  rfl

@[simp] theorem jvp_apply (p : Prim) (e : Expr ι) (x v : ι → ℝ) :
    (apply p e).jvp x v = p.slope (e.eval x) * e.jvp x v := by
  simp only [jvp, run, Prim.dual, seed_snd, run_primal, seed_fst]

/-- Correctness along every coordinatewise differentiable input path. -/
theorem hasDerivAt_path (e : Expr ι) {γ : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (h : e.Valid (γ t)) (hγ : ∀ i, HasDerivAt (fun s => γ s i) (v i) t) :
    HasDerivAt (fun s => e.eval (γ s)) (e.jvp (γ t) v) t := by
  induction e with
  | var i => exact hγ i
  | const c => exact hasDerivAt_const _ _
  | plus e f he hf =>
    rw [jvp_plus]
    exact (he h.1).add (hf h.2)
  | times e f he hf =>
    rw [jvp_times]
    exact (he h.1).mul (hf h.2)
  | apply p e he =>
    rw [jvp_apply]
    exact (p.cert _ h.2).comp t (h := fun s => e.eval (γ s)) (he h.1)

/-- Forward mode on a straight line without any finiteness restriction on inputs. -/
theorem hasDerivAt_line (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    HasDerivAt (fun t : ℝ => e.eval (fun i => x i + t * v i)) (e.jvp x v) 0 := by
  let γ := fun (t : ℝ) (i : ι) => x i + t * v i
  have hzero : γ 0 = x := by funext i; simp [γ]
  have hγ (i : ι) : HasDerivAt (fun s => γ s i) (v i) 0 := by
    simpa only [γ, one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  simpa only [hzero] using e.hasDerivAt_path (γ := γ) (hzero.symm ▸ h) hγ

section Finite
variable [Fintype ι]

theorem differentiableAt (e : Expr ι) {x : ι → ℝ} (h : e.Valid x) :
    DifferentiableAt ℝ e.eval x := by
  induction e with
  | var i => exact differentiableAt_apply i x
  | const c => exact differentiableAt_const _
  | plus e f he hf => exact (he h.1).add (hf h.2)
  | times e f he hf => exact (he h.1).mul (hf h.2)
  | apply p e he => exact (p.cert _ h.2).differentiableAt.comp _ (he h.1)

/-- Agreement with Mathlib's continuous linear Fréchet derivative. -/
theorem jvp_eq_fderiv (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    e.jvp x v = fderiv ℝ e.eval x v := by
  let γ := fun t : ℝ => x + t • v
  have hzero : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h' : DifferentiableAt ℝ e.eval (γ 0) := hzero.symm ▸ e.differentiableAt h
  have hc := h'.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hzero] at hc
  exact (e.hasDerivAt_line x v h).unique hc

variable [DecidableEq ι]

/-- Reverse pass as a function of the incoming cotangent. The value is cached
by the closure to avoid referring to the original expression in the pass. -/
def reverse : Expr ι → (ι → ℝ) → ℝ × (ℝ → ι → ℝ)
  | var i, x => (x i, fun s => Pi.single i s)
  | const c, _ => (c, fun _ => 0)
  | plus e f, x =>
    let a := e.reverse x
    let b := f.reverse x
    (a.1 + b.1, fun s => a.2 s + b.2 s)
  | times e f, x =>
    let a := e.reverse x
    let b := f.reverse x
    (a.1 * b.1, fun s => a.2 (s * b.1) + b.2 (s * a.1))
  | apply p e, x =>
    let a := e.reverse x
    (p.val a.1, fun s => a.2 (s * p.slope a.1))

omit [Fintype ι] in
@[simp] theorem reverse_primal (e : Expr ι) (x : ι → ℝ) : (e.reverse x).1 = e.eval x := by
  induction e <;> simp_all [reverse, eval]

/-- Algebraic adjoint identity, valid even before analytic domain guards are invoked. -/
theorem adjoint (e : Expr ι) (x v : ι → ℝ) (s : ℝ) :
    (∑ i, (e.reverse x).2 s i * v i) = s * e.jvp x v := by
  induction e generalizing s with
  | var i =>
    simp [reverse, Pi.single_apply, ite_mul]
  | const c => simp [reverse]
  | plus e f he hf =>
    simp only [reverse, Pi.add_apply, add_mul, Finset.sum_add_distrib, he, hf, jvp_plus]
    ring
  | times e f he hf =>
    simp only [reverse, Pi.add_apply, add_mul, Finset.sum_add_distrib, he, hf, jvp_times,
      reverse_primal]
    ring
  | apply p e he =>
    simp only [reverse, he, reverse_primal, jvp_apply]
    ring

def gradient (e : Expr ι) (x : ι → ℝ) := (e.reverse x).2 1

theorem gradient_correct (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    (∑ i, e.gradient x i * v i) = fderiv ℝ e.eval x v := by
  rw [gradient, adjoint, one_mul, jvp_eq_fderiv e x v h]

theorem gradient_coordinate (e : Expr ι) (x : ι → ℝ) (i : ι) (h : e.Valid x) :
    e.gradient x i = fderiv ℝ e.eval x (Pi.single i 1) := by
  simpa [Pi.single_apply, mul_ite] using e.gradient_correct x (Pi.single i 1) h

end Finite

section Generated
variable {A B : Type*} (α : Scale A) (β : Scale B)

/-- Interpret the real-valued expression in the output coordinates of β. -/
def generated (e : Expr Unit) : A → B :=
  GK.lift α β (fun t => e.eval (fun _ => t))

/-- A single forward pass, with a unit perturbation on the decoded input. -/
def forward (e : Expr Unit) (x : A) : B × B :=
  let y := e.run (fun _ => seed (α.symm x) 1)
  (β y.fst, β y.snd)

theorem forward_value (e : Expr Unit) (x : A) :
    (forward α β e x).1 = generated α β e x := by
  simp [forward, generated, GK.lift]

theorem forward_hasD (e : Expr Unit) (x : A)
    (h : e.Valid (fun _ => α.symm x)) :
    GK.HasD α β (generated α β e) (forward α β e x).2 x := by
  unfold GK.HasD generated forward
  rw [coord_lift]
  simp only [Equiv.symm_apply_apply]
  exact e.hasDerivAt_path (γ := fun t _ => t) (v := fun _ => 1) h
    (fun _ => hasDerivAt_id' _)

theorem forward_correct (e : Expr Unit) (x : A) (h : e.Valid (fun _ => α.symm x)) :
    forward α β e x = (generated α β e x, GK.D α β (generated α β e) x) :=
  Prod.ext (forward_value α β e x) (forward_hasD α β e x h).D_eq.symm

/-- Any expression whose coordinates describe f can directly certify its derivative. -/
theorem hasD_of_coord {f : A → B} (e : Expr Unit) (x : A)
    (he : GK.coord α β f = fun t => e.eval (fun _ => t))
    (h : e.Valid (fun _ => α.symm x)) :
    GK.HasD α β f (forward α β e x).2 x := by
  have hf : generated α β e = f := by
    rw [generated, ← he, lift_coord]
  exact hf ▸ forward_hasD α β e x h

end Generated

/-- A nonconstant elasticity. The input-output curve is exp((log x)²);
the bigeometric derivative has ordinary value x². -/
theorem log_square (x : GK.Pos) :
    GK.HasD geometric geometric (fun y => geometric (Real.log y.val ^ 2))
      (geometric (2 * Real.log x.val)) x := by
  let e : Expr Unit := times (var ()) (var ())
  have h : e.Valid (fun _ => geometric.symm x) := ⟨trivial, trivial⟩
  have he : generated geometric geometric e = fun y => geometric (Real.log y.val ^ 2) := by
    funext y
    simp only [generated, GK.lift, e, eval, geometric_symm, sq]
  have hd : (forward geometric geometric e x).2 = geometric (2 * Real.log x.val) := by
    change geometric (e.jvp (fun _ => geometric.symm x) (fun _ => 1)) = _
    simp [e, eval, two_mul]
  rw [← hd, ← he]
  exact forward_hasD geometric geometric e x h

/-- The reverse pass accumulates contributions when a variable occurs twice. -/
theorem example_gradient (x : Bool → ℝ) :
    (plus (times (var true) (var false)) (apply Prim.exp (var true))).gradient x true =
      x false + Real.exp (x true) := by
  simp [gradient, reverse, Prim.exp]

end Expr
end GK.AD
