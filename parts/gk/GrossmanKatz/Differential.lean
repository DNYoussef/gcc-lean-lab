import GrossmanKatz.Arithmetic

/-! # Limits, gradients, differential rules and uniformity
Non-Newtonian Calculus §§6.1–6.3, 6.9. The operator D follows Mathlib's
total convention. Use HasD to certify that a derivative actually exists.

## What this file proves

Limits, continuity, derivatives and the usual differentiation rules for functions `f : A -> B`
between two generated arithmetics (generators `alpha` on the input, `beta` on the output):

* `hasD_iff_limit` characterizes `HasD` by the limit of generated difference quotients.
  Given `HasD`, the value is unique and equals `D` (`HasD.unique`, `HasD.D_eq`), and
  the function is continuous at that point (`HasD.contAt`).
* Rules, with every operation taken in the output arithmetic: sum, difference, constant multiple,
  product, quotient (denominator not the zero `beta 0`) and the chain rule (`HasD.comp`), where the
  inner derivative is first converted to the outer arithmetic.
* `mean_value`: suppose a < b in the generated order, f is continuous on the closed interval
  and differentiable at every interior point. At some interior point the generated derivative
  equals the gradient from a to b.
* `isUniform_iff`: a continuous function sending equal input increments to equal output
  increments is exactly a uniform function, i.e. one whose coordinate function is affine.

## Idea of the argument

Every definition is the ordinary real one applied to the coordinate function
`coord alpha beta f`, so each rule is the classical rule for that real function. Decoding turns
the generated operation into the real one (`coord_def` and `simpa` unfold the encodings, which
cancel because `alpha` and `beta` are bijections), the classical Mathlib theorem is applied, and
the answer is read back. The mean value theorem is Mathlib's for the coordinate function. The
uniform characterization uses that a continuous additive real function is linear.

## How the route compares with the literature

[GrossmanKatz1972], Sect. 6.1, pp. 38-39, defines the star-limit and continuity. Sect. 6.2,
pp. 39-40, describes continuous equal-increment functions by a generated affine formula
and gives the gradient. Sect. 6.3, p. 40, defines the derivative by a quotient limit and states
the sum and constant-multiple rules. Sect. 6.8, pp. 44-45, identifies the corresponding real
calculus through `beta^-1 f alpha`. Sect. 6.9, p. 47, states the first mean value theorem for
the two-generator calculus. The preface, p. vi, says the book omits proofs. The chain rule for
Frechet derivatives is stated in "Properties" of [WikiFrechet2026].
For `a < b`, continuity on `[a, b]` and differentiability on `(a, b)` give some `c` in `(a, b)`
with derivative equal to the endpoint slope. See [WikiMVT2026], "Statement" and "Proof". The
classical fact that a continuous additive real function is linear is
Proposition 1.1.4 of [Leinster2021] and is listed in the lead of [WikiCauchyFE2026].

Routes. We apply Mathlib's `exists_deriv_eq_slope` to the coordinate function and
translate the conclusion back. We have not compared the proof inside Mathlib with the source.
Uniform characterization: [Leinster2021] proves linearity from additivity by showing
`f(q) = q f(1)` for rational `q` (Lemma 1.1.2 at 1) and then comparing with `x |-> f(1) x`, both
continuous and equal on the dense rationals.
In Lean, equal increments give `F(x + y) - F(x) = F(y) - F(0)` for the coordinate function `F`.
Thus `T(x) = F(x) - F(0)` is additive. It is continuous, so applying `map_real_smul` to `T` at
`t` and `1` gives `T(t) = t * T(1)`.

Scope. `D` is total, with value `beta 0` where no derivative exists. Use `HasD` or `DiffAt`
to assert existence. The quotient rule needs the denominator value to differ from `beta 0`.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972. Fourth printing, July 1978, ISBN 0912938013.
* [WikiFrechet2026] Wikipedia contributors, "Frechet derivative", "Properties" (chain rule).
  https://en.wikipedia.org/wiki/Special:PermanentLink/1376856817#Properties
* [WikiMVT2026] Wikipedia contributors, "Mean value theorem", "Statement" and "Proof".
  https://en.wikipedia.org/wiki/Special:PermanentLink/1381690119#Statement
* [WikiCauchyFE2026] Wikipedia contributors, "Cauchy's functional equation", lead.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1388289445
* [Leinster2021] T. Leinster, "Entropy and Diversity: The Axiomatic Approach", Cambridge
  University Press (arXiv:2012.02113; arXiv front matter dated 2020, the book is listed as 2021)
  (Section 1.1, Lemma 1.1.2 and Proposition 1.1.4 in the PDF numbering).
-/
noncomputable section
open Filter Topology Set
namespace GK
variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {f g : A → B} {a b : A} {d e : B}

/-- `f` tends to `b` as the input approaches `a` (through other points): in coordinates, the
real function `coord alpha beta f` tends to `beta.symm b` along the punctured neighbourhood of
`alpha.symm a`. The value of `f` at `a` itself plays no role. -/
def TendsTo (α : Scale A) (β : Scale B) (f : A → B) (a : A) (b : B) : Prop :=
  Tendsto (coord α β f) (𝓝[≠] (α.symm a)) (𝓝 (β.symm b))

/-- `f` is continuous at `a`: the coordinate function is continuous at `alpha.symm a`. -/
def ContAt (α : Scale A) (β : Scale B) (f : A → B) (a : A) : Prop :=
  ContinuousAt (coord α β f) (α.symm a)

/-- `f` is continuous between `a` and `b`: the coordinate function is continuous on the closed
interval between the coordinates of `a` and `b` (`uIcc` allows either order). -/
def ContOn (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : Prop :=
  ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))

/-- `f` is differentiable at `a`: the coordinate function is differentiable at `alpha.symm a`. -/
def DiffAt (α : Scale A) (β : Scale B) (f : A → B) (a : A) : Prop :=
  DifferentiableAt ℝ (coord α β f) (α.symm a)

/-- A limit is determined: two limits of the same function at `a` coincide (limits in the reals
are determined, and `beta.symm` is injective). -/
theorem TendsTo.unique (h : TendsTo α β f a d) (h' : TendsTo α β f a e) : d = e :=
  β.symm.injective (tendsto_nhds_unique h h')

/-- A function continuous at `a` tends to its own value `f a` there. -/
theorem ContAt.tendsTo (h : ContAt α β f a) : TendsTo α β f a (f a) := by
  -- Rewrite the target `beta.symm (f a)` as the coordinate function evaluated at `alpha.symm a`;
  -- then continuity at that point gives the limit along any subfilter, including punctured ones.
  unfold TendsTo
  rw [← coord_symm α β f a]
  exact (show ContinuousAt (coord α β f) (α.symm a) from h).continuousWithinAt

/-- A function with a derivative at `a` is continuous at `a` (differentiable implies
continuous, in coordinates). -/
theorem HasD.contAt (h : HasD α β f d a) : ContAt α β f a :=
  HasDerivAt.continuousAt h

/-- A function with a derivative at `a` is differentiable at `a`. -/
theorem HasD.diffAt (h : HasD α β f d a) : DiffAt α β f a :=
  HasDerivAt.differentiableAt h

/-- The value of a derivative is determined: two derivative values at the same point are equal
(a real function has at most one derivative, and `beta.symm` is injective). -/
theorem HasD.unique (h : HasD α β f d a) (k : HasD α β f e a) : d = e :=
  β.symm.injective (HasDerivAt.unique h k)

/-- If a derivative exists, the total operator `D` returns it. -/
theorem HasD.D_eq (h : HasD α β f d a) : D α β f a = d := by
  rw [D, HasDerivAt.deriv h, Equiv.apply_symm_apply]

/-- If `f` is differentiable at `a`, then `D f a` is a derivative value: this complements
`HasD.D_eq` by recovering existence from `DiffAt`. -/
theorem DiffAt.hasD (h : DiffAt α β f a) : HasD α β f (D α β f a) a := by
  rw [HasD, D, Equiv.symm_apply_apply]
  exact DifferentiableAt.hasDerivAt h

/-- Differentiable at `a` means some derivative value exists. -/
theorem diffAt_iff : DiffAt α β f a ↔ ∃ d, HasD α β f d a :=
  ⟨fun h => ⟨_, h.hasD⟩, fun ⟨_, h⟩ => h.diffAt⟩

/-- The gradient is symmetric in its two endpoints: swapping `a` and `b` negates both the
numerator and the denominator of the difference quotient, so the quotient is unchanged. -/
theorem gradient_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    gradient α β f b a = gradient α β f a b := by
  -- Unfold the quotient, flip the sign of numerator and denominator (`neg_sub`), and cancel the two
  -- minus signs (`neg_div_neg_eq`).
  unfold gradient
  rw [← neg_sub, ← neg_sub (α.symm b), neg_div_neg_eq]

/-- The derivative as a limit of difference quotients: `HasD` holds with value `d` exactly when
the generated gradients `gradient f a x` tend to `d` as `x -> a`, `x != a`. This is the
textbook definition of the derivative, written in the generated arithmetic. -/
theorem hasD_iff_limit : HasD α β f d a ↔ TendsTo α β (gradient α β f a) a d := by
  -- The coordinate function of the gradient (as a function of the second endpoint) is the real
  -- slope function of the coordinate function of `f` at the coordinate of `a`; this uses that
  -- encoding and decoding cancel, which `simp` checks.
  have heq : coord α β (gradient α β f a) = slope (coord α β f) (α.symm a) := by
    funext t
    rw [slope_def_field, coord_symm]
    simp [coord, gradient]
  -- Mathlib's `hasDerivAt_iff_tendsto_slope` is the real statement: derivative iff slopes converge.
  rw [HasD, TendsTo, heq, hasDerivAt_iff_tendsto_slope]

/-- The coordinate function written out: `t |-> beta.symm (f (alpha t))`. -/
theorem coord_def (α : Scale A) (β : Scale B) (f : A → B) :
    coord α β f = fun t => β.symm (f (α t)) := rfl

/-- A constant function has derivative `beta 0` (the zero of the output arithmetic) everywhere,
because its coordinate function is a real constant, whose derivative is 0. -/
theorem hasD_const (α : Scale A) (β : Scale B) (c : B) (x : A) :
    HasD α β (fun _ => c) (β 0) x := by
  simpa [HasD, coord_def] using hasDerivAt_const (α.symm x) (β.symm c)

/-- The conversion map `convert alpha beta` has derivative `beta 1` (the unit of the output
arithmetic) everywhere: in coordinates it is the identity `t |-> t`. -/
theorem hasD_convert (α : Scale A) (β : Scale B) (x : A) :
    HasD α β (convert α β) (β 1) x := by
  simpa [HasD, coord_def, convert] using hasDerivAt_id' (α.symm x)

/-- Sum rule: the derivative of the generated sum is the generated sum of the derivatives. In
coordinates it is the real sum rule, since the encodings cancel. -/
theorem HasD.add (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.add β (f x) (g x)) (GK.add β d e) a := by
  simpa [HasD, coord_def, GK.add] using HasDerivAt.add h k

/-- Difference rule, the same as the sum rule with subtraction. -/
theorem HasD.sub (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.sub β (f x) (g x)) (GK.sub β d e) a := by
  simpa [HasD, coord_def, GK.sub] using HasDerivAt.sub h k

/-- Constant-multiple rule: multiplying `f` by a fixed `c` (generated product) multiplies the
derivative by `c`. In coordinates this is `(k g)' = k g'` with `k = beta.symm c`. -/
theorem HasD.const_mul (h : HasD α β f d a) (c : B) :
    HasD α β (fun x => GK.mul β c (f x)) (GK.mul β c d) a := by
  simpa [HasD, coord_def, GK.mul] using HasDerivAt.const_mul (β.symm c) h

/-- Product rule: `(f g)' = f' g + f g'`, every product and sum taken in the output arithmetic.
In coordinates it is the real product rule (Leibniz rule). -/
theorem HasD.mul (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.mul β (f x) (g x))
      (GK.add β (GK.mul β d (g a)) (GK.mul β (f a) e)) a := by
  simpa [HasD, coord_def, GK.add, GK.mul] using HasDerivAt.mul h k

/-- Quotient rule: `(f / g)' = (f' g - f g') / g^2`, with each operation generated. It needs
`g a` to differ from the zero `beta 0` of the output arithmetic, which is exactly the
hypothesis of the real quotient rule on the coordinate function. -/
theorem HasD.div (h : HasD α β f d a) (k : HasD α β g e a) (hne : g a ≠ β 0) :
    HasD α β (fun x => GK.div β (f x) (g x))
      (GK.div β (GK.sub β (GK.mul β d (g a)) (GK.mul β (f a) e)) (GK.mul β (g a) (g a))) a := by
  -- The real quotient rule needs a nonzero denominator: the coordinate of `g a` is nonzero
  -- because `g a` is not `beta 0` and `beta.symm` is injective.
  have hn : coord α β g (α.symm a) ≠ 0 := by
    rw [coord_symm]; exact mt β.symm_apply_eq.mp hne
  -- Apply the real quotient rule `HasDerivAt.div`. On real coordinates, `pow_two` rewrites the
  -- square of `beta.symm (g a)` as its product with itself.
  simpa [HasD, coord_def, GK.div, GK.sub, GK.mul, pow_two] using HasDerivAt.div h k hn

/-- Chain rule: `(u o f)'(a) = u'(f a) * f'(a)`. The inner derivative `d` lives in `B`, but the
outer derivative `q` lives in `C`, so `d` is first converted to `C` (`convert beta gamma d`, the
same real number re-encoded) before the generated product in `C`. Here `u` has a derivative at
the point `f a` and `f` has one at `a`. -/
theorem HasD.comp {u : B → C} {q : C} (hu : HasD β γ u q (f a)) (hf : HasD α β f d a) :
    HasD α γ (u ∘ f) (GK.mul γ q (convert β γ d)) a := by
  -- The real chain rule for the coordinate functions. `comp_of_eq` is the version where the
  -- inner value is known only up to equality: the coordinate of `f a` is `beta.symm (f a)`.
  have h := HasDerivAt.comp_of_eq (α.symm a) hu hf (coord_symm α β f a).symm
  simpa [HasD, coord_def, GK.mul, convert, Function.comp_def] using h

/-- The coordinate function of `D f` is the real derivative of the coordinate function of `f`
(encoding and decoding cancel). -/
@[simp] theorem coord_D (α : Scale A) (β : Scale B) (f : A → B) :
    coord α β (D α β f) = deriv (coord α β f) := by
  funext t
  simp [coord, D]

/-- The `n`-th iterate of `D` has, in coordinates, the `n`-th real derivative: applying `D`
once more corresponds to applying `deriv` once more (induction on `n`). -/
theorem coord_iterate_D (α : Scale A) (β : Scale B) (f : A → B) (n : ℕ) :
    coord α β ((D α β)^[n] f) = (deriv^[n]) (coord α β f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coord_D, ih]

/-- Mean value theorem. If `a < b` (in the generated order), `f` is continuous between `a` and
`b` and differentiable at every point strictly between them, then some `c` strictly between has
derivative value equal to the generated gradient of `f` from `a` to `b`. It is the real Lagrange
theorem for the coordinate function, translated back. -/
theorem mean_value (hab : lt α a b) (hc : ContOn α β f a b)
    (hd : ∀ x, lt α a x → lt α x b → DiffAt α β f x) :
    ∃ c, lt α a c ∧ lt α c b ∧ HasD α β f (gradient α β f a b) c := by
  -- Pass to coordinates: `a < b` becomes `alpha.symm a < alpha.symm b`, and the closed interval
  -- between them is `Icc` because the endpoints are ordered. This gives the continuity
  -- hypothesis of the real theorem.
  unfold lt at hab
  rw [ContOn, uIcc_of_le hab.le] at hc
  -- Differentiability of the coordinate function at every interior real point `t`: the point `t`
  -- is `alpha.symm (alpha t)`, and `alpha t` lies strictly between `a` and `b` by hypothesis.
  have hp (t : ℝ) (ht : t ∈ Ioo (α.symm a) (α.symm b)) :
      DifferentiableAt ℝ (coord α β f) t := by
    simpa only [DiffAt, Equiv.symm_apply_apply] using
      hd (α t) (by simpa [lt] using ht.1) (by simpa [lt] using ht.2)
  -- Mathlib's real mean value theorem: some `t` strictly between the coordinates where the
  -- derivative of the coordinate function equals the slope between the endpoints.
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (coord α β f) hab hc
    (fun t ht => (hp t ht).differentiableWithinAt)
  -- Take `c = alpha t`. It lies strictly between `a` and `b`, and the derivative of the coordinate
  -- function at `t` equals the slope, which is the coordinate of the gradient; so `HasD` holds.
  refine ⟨α t, by simpa [lt] using ht.1, by simpa [lt] using ht.2, ?_⟩
  simpa [HasD, gradient] using (hp t ht).hasDerivAt.congr_deriv he

/-- The coordinate function of a uniform function is the affine map `t |-> m * t + c`. -/
@[simp] theorem coord_uniform (α : Scale A) (β : Scale B) (m c : ℝ) :
    coord α β (uniform α β m c) = fun t => m * t + c := coord_lift _ _ _

/-- A uniform function has the constant derivative `beta m` at every point: the derivative of
`m * t + c` is `m`. -/
theorem uniform_hasD (α : Scale A) (β : Scale B) (m c : ℝ) (x : A) :
    HasD α β (uniform α β m c) (β m) x := by
  simpa [HasD] using ((hasDerivAt_id' (α.symm x)).const_mul m).add_const c

/-- The gradient of a uniform function between two distinct points is `beta m`, the same as its
derivative: an affine function has the same slope between any two points. -/
theorem uniform_gradient (β : Scale B) (m c : ℝ) (hne : a ≠ b) (α : Scale A) :
    gradient α β (uniform α β m c) a b = β m := by
  -- Unfold to the real quotient `(m b' + c - (m a' + c)) / (b' - a')`, where `a'`, `b'` are the
  -- coordinates; the encoding `beta` cancels on both sides.
  simp only [gradient, uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  -- The denominator `b' - a'` is nonzero because `a != b` and decoding is injective.
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  -- Clear the denominator. `ring` then checks `m * b' + c - (m * a' + c) = m * (b' - a')`, a
  -- polynomial identity.
  apply (div_eq_iff hn).mpr
  ring

/-- The property of being uniform in the sense of equal increments: `f` has a continuous
coordinate function, and whenever the generated difference `b - a` equals `d - c` in the input
arithmetic, the generated difference `f b - f a` equals `f d - f c` in the output arithmetic. -/
def IsUniform (α : Scale A) (β : Scale B) (f : A → B) : Prop :=
  Continuous (coord α β f) ∧ ∀ a b c d, sub α b a = sub α d c →
    GK.sub β (f b) (f a) = GK.sub β (f d) (f c)

/-- The continuous equal-increment property holds exactly for the uniform functions, those with
affine coordinate function `t |-> m * t + c`. The proof reduces equal increments to Cauchy's
additive equation for `F(x) - F(0)`, and a continuous additive real function is linear. -/
theorem isUniform_iff : IsUniform α β f ↔ ∃ m c : ℝ, f = uniform α β m c := by
  constructor
  · rintro ⟨hcont, heq⟩
    -- Let `F` be the coordinate function; it is continuous by hypothesis.
    let F := coord α β f
    -- Apply the equal-increment property to the points with coordinates `x, x + y` and `0, y`: both
    -- input differences have coordinate `y`, so the output differences agree:
    -- `F(x + y) - F(x) = F(y) - F(0)`.
    have hdiff (x y : ℝ) : F (x + y) - F x = F y - F 0 := by
      exact β.injective (heq (α x) (α (x + y)) (α 0) (α y) (by simp [sub]))
    -- `T(x) = F(x) - F(0)` is additive: `T(x + y) = T(x) + T(y)` is the identity just proved,
    -- rearranged by `linarith` (a linear identity in the real numbers `F(x+y), F(x), F(y), F(0)`).
    let T : ℝ →+ ℝ :=
      { toFun := fun x => F x - F 0
        map_zero' := sub_self _
        map_add' := by intro x y; linarith [hdiff x y] }
    -- `T` is continuous, being `F` minus a constant.
    have hc : Continuous T := hcont.sub continuous_const
    -- Candidate parameters: slope `m = T(1)` and intercept `c = F(0)`.
    refine ⟨T 1, F 0, ?_⟩
    -- Applying `map_real_smul` to the continuous additive map `T` at `t` and `1` gives
    -- `T(t) = t * T(1)`. Adding back `F(0)` gives `F(t) = T(1) * t + F(0)`.
    have hf : F = fun t => T 1 * t + F 0 := by
      funext t
      have ht := map_real_smul T hc t 1
      rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at ht
      change F t - F 0 = _ at ht
      exact sub_eq_iff_eq_add.mp ht
    -- `f` is the lift of its coordinate function (`lift_coord`), and that function is affine, so
    -- `f` is the uniform function with these parameters.
    exact (lift_coord α β f).symm.trans (congrArg (lift α β) hf)
  · rintro ⟨m, c, rfl⟩
    -- Conversely a uniform function has an affine, hence continuous, coordinate function
    -- (`fun_prop`); the increment property is checked on the real coordinates below.
    refine ⟨by rw [coord_uniform]; fun_prop, ?_⟩
    intro a b c' d h
    -- Decode `b - a = d - c'` into `b' - a' = d' - c0`. Here `a'`, `b'`, `d'` are the real
    -- coordinates of `a`, `b`, `d` and `c0` is the real coordinate of `c'`.
    simp only [sub, Equiv.apply_eq_iff_eq] at h
    simp only [sub, uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    -- Goal: `m b' + c - (m a' + c) = m d' + c - (m c0 + c)`, with `c0` the coordinate of the third
    -- point. Left minus right is `m` times (`b' - a'` minus `d' - c0`), so it is `m` times the
    -- hypothesis `b' - a' = d' - c0`; `linear_combination` checks this.
    linear_combination m * h

end GK
