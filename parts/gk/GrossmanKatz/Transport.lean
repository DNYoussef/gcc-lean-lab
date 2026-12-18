import GrossmanKatz.Integral

/-! # Moving results between calculi
Sections 6.8–6.9 and 9.2 of Non-Newtonian Calculus. Re-encoding the entire
problem and translating a graph within a fixed calculus are different operations.

## What this file proves

Two ways of moving a function. (1) `transport`: given two pairs of generators, `(alpha, beta)`
and `(sigma, tau)`, send `f : A -> B` to the function `X -> Y` with the same coordinate function.
Limits, continuity, gradients, generated derivatives, `D`, integrability, integrals, averages
and uniform functions all commute with `transport`, up to
`convert` on the arguments and values (`transport_hasD`, `transport_integral`,
`transport_average`, ...), and transporting back returns `f` (`transport_back`). (2) `shift`:
translate the graph of `f`
inside one calculus by `(p, q)` using the generated arithmetic. The gradient between translated
points is the old gradient (`shift_gradient`), and a generated derivative exists at a point
exactly when it exists at its translate, with the same value (`shift_hasD_iff`).

## Idea of the argument

Transport does not change coordinates at all: `coord sigma tau (transport f) = coord alpha beta f`
(`coord_transport`); the proofs also use `sigma.symm (convert alpha sigma a) = alpha.symm a` and the
analogous identity for values, so each statement is a short unfolding. For the shift, in coordinates
it is the real translation `t |-> F(t - p') + q'` (with `p'`, `q'` the coordinates of `p`, `q`),
which preserves derivatives by the chain rule and a constant shift. Translating by the inverse
amount gives the converse.

## How the route compares with the published one

Statements. In coordinates this library's general calculus is the classical calculus of
`beta^-1 f alpha` mapped back, which is what makes `transport` a relabelling. The authors' site
gives the general construction of a calculus from two generators in its Appendix 1; the book
[GrossmanKatz1972] was not opened, and its section numbers named in the first lines are
secondhand and unchecked. Conjugation of a map by a homeomorphism, which carries iterates,
orbits and dynamics across, is the analogy in [WikiTopConj2026] (sections Definition and
Discussion; it treats self-maps and flows, and takes derivatives only in a separate section on
smooth equivalence). We did not find the statements about generated derivatives, integrals and
averages stated in the sources consulted.
Caution: generated derivatives, integrals and their rules are the subject of [GrossmanKatz1972],
which was not opened, so this only reports the sources read and should not be read as a claim
that the statements are new. No published proof of the transport or shift theorems
was read, so the routes are "no published proof read".

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, 1972
  (original publication year), isbn:0912938013 (the authors' web site was read; the book was
  not opened for this file).
* [WikiTopConj2026] Wikipedia, "Topological conjugacy" (sections Definition and Discussion;
  opened 2026-12).
-/
noncomputable section
open Filter Topology Set
namespace GK

section Change
variable {A B X Y : Type*} (α : Scale A) (β : Scale B) (σ : Scale X) (τ : Scale Y)
  (f : A → B) (a b : A) (d : B)

/-- Apply the two arithmetic isomorphisms to the graph of f. The result has the same coordinate
function as `f`, read through the new generators `sigma`, `tau`. -/
def transport : X → Y := lift σ τ (coord α β f)

/-- The transported function has the same coordinate function as `f`. Coordinate calculations
therefore give the same real results, which are then encoded in the new output realm. -/
@[simp] theorem coord_transport : coord σ τ (transport α β σ τ f) = coord α β f :=
  coord_lift _ _ _

/-- At the converted point the transported function takes the converted value: the graph point
`(a, f a)` goes to `(convert a, convert (f a))`. -/
@[simp] theorem transport_apply :
    transport α β σ τ f (convert α σ a) = convert β τ (f a) := by
  simp [transport, lift, convert]

/-- Transporting by `sigma`, `tau` and then back by `alpha`, `beta` returns `f`. -/
@[simp] theorem transport_back :
    transport σ τ α β (transport α β σ τ f) = f := by simp [transport]

/-- A generated limit is preserved: the transported function tends to the converted value at
the converted point iff `f` tends to `d` at `a`. Both are the real limit of the same coordinate
function. -/
theorem transport_limit :
    TendsTo σ τ (transport α β σ τ f) (convert α σ a) (convert β τ d) ↔ TendsTo α β f a d := by
  simp [TendsTo, convert]

/-- Continuity at a point is preserved (same coordinate function, same real point). -/
theorem transport_contAt :
    ContAt σ τ (transport α β σ τ f) (convert α σ a) ↔ ContAt α β f a := by
  simp [ContAt, convert]

/-- Continuity between two points is preserved: both conditions concern the same real function
on the same closed coordinate interval, because converting the endpoints preserves their
coordinates. -/
theorem transport_contOn :
    ContOn σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) ↔ ContOn α β f a b := by
  simp [ContOn, convert]

/-- The gradient between two points is carried by `convert`: the coordinate difference quotient
is the same (the secant slope for distinct endpoints, zero at equal endpoints), only encoded by
`tau` instead of `beta`. -/
theorem transport_gradient :
    gradient σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (gradient α β f a b) := by
  simp only [gradient, transport_apply]
  simp [convert]

/-- A generated derivative `d` of `f` at `a` is a generated derivative `convert d` of the
transported function at `convert a`, and conversely. Same real derivative of the same coordinate
function. -/
theorem transport_hasD :
    HasD σ τ (transport α β σ τ f) (convert β τ d) (convert α σ a) ↔ HasD α β f d a := by
  simp [HasD, convert]

/-- The total derivative operator `D` commutes with transport, up to `convert`: both sides
encode the same value of Lean's real `deriv` at the same input coordinate (zero where
differentiation fails). -/
theorem transport_D :
    D σ τ (transport α β σ τ f) (convert α σ a) = convert β τ (D α β f a) := by
  simp [D, convert]

/-- Integrability is preserved (same coordinate function, same real interval). -/
theorem transport_integrable :
    IntegrableOnScale σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) ↔
    IntegrableOnScale α β f a b := by simp [IntegrableOnScale, convert]

/-- The generated integral commutes with transport: the real integral is unchanged, and only
the output encoding is replaced, giving `convert` of the old value. -/
theorem transport_integral :
    integral σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (integral α β f a b) := by simp [integral, convert]

/-- The generated average commutes with transport, up to `convert`: the real integral in the
numerator and the signed coordinate length in the denominator are both preserved, and the
quotient is then encoded with the new output scale. -/
theorem transport_average :
    average σ τ (transport α β σ τ f) (convert α σ a) (convert α σ b) =
      convert β τ (average α β f a b) := by simp [average, convert]

/-- A uniform function `m t + c` of the coordinates transports to the uniform function with the
same `m`, `c` for the new generators. -/
theorem transport_uniform (m c : ℝ) :
    transport α β σ τ (uniform α β m c) = uniform σ τ m c := by
  simp [transport, uniform]

end Change

section Shift
variable {A B : Type*} {α : Scale A} {β : Scale B} {f : A → B} {a b : A} {d : B}

/-- The graph (x,y) moves to (x ⊕ p, y ⊕ q). In log coordinates these
translations are independent positive rescalings of x and y. Here `(+)` is the generated sum of the
respective arithmetic. As a formula: `shift p q f x = f (x (-) p) (+) q`, with `(-)` the generated
difference. In coordinates it is `t |-> F (t - p') + q'`. The remark on log coordinates refers to
exponential scales, where adding `p'`, `q'` multiplies the variables by `exp p'`, `exp q'`. -/
def shift (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (x : A) : B :=
  add β (f (sub α x p)) q

/-- At `a (+) p` the shifted function subtracts `p` from the input before evaluating `f`; in
coordinates `(a' + p') - p' = a'`, leaving the output `f a (+) q`. -/
@[simp] theorem shift_apply (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (a : A) :
    shift α β p q f (add α a p) = add β (f a) q := by
  simp [shift, sub, add]

/-- The gradient between translated points equals the gradient between the original points: the
rise and the run are both unchanged by a translation. -/
theorem shift_gradient (α : Scale A) (β : Scale B) (p : A) (q : B) (f : A → B) (a b : A) :
    gradient α β (shift α β p q f) (add α a p) (add α b p) = gradient α β f a b := by
  simp only [gradient, shift_apply]
  simp [add]

/-- A generated derivative is preserved by translating the graph: if `f` has derivative `d` at
`a`, the translated function has the same derivative `d` at `a (+) p`. In coordinates the shifted
function is `F (t - p') + q'`; the chain rule with the inner map `t |-> t - p'` (derivative 1)
and adding a constant leave the derivative unchanged. -/
theorem HasD.shift (h : HasD α β f d a) (p : A) (q : B) :
    HasD α β (GK.shift α β p q f) d (GK.add α a p) := by
  -- `t` is the translated base point: its coordinate is `alpha.symm a + alpha.symm p`
  let t := α.symm a + α.symm p
  have hu : HasDerivAt (fun x => x - α.symm p) 1 t :=
    (hasDerivAt_id' t).sub_const _
  have hcomp := HasDerivAt.comp_of_eq t h hu (by simp [t])
  simpa [HasD, coord_def, GK.shift, GK.add, GK.sub, Function.comp_def, t] using
    hcomp.add_const (β.symm q)

/-- The converse of `HasD.shift`: a derivative at the translated point comes from the same
derivative at the original point. Translate back by the additive inverses of `p` and `q` (negate
their real coordinates and encode), which undoes the shift (`hf`), and apply `HasD.shift` once
more. -/
theorem shift_hasD_iff (p : A) (q : B) :
    HasD α β (shift α β p q f) d (add α a p) ↔ HasD α β f d a := by
  refine ⟨fun h => ?_, fun h => h.shift p q⟩
  have ht := h.shift (α (-α.symm p)) (β (-β.symm q))
  have hf : shift α β (α (-α.symm p)) (β (-β.symm q)) (shift α β p q f) = f := by
    funext x; simp [shift, add, sub]
  rw [hf] at ht
  simpa [add] using ht
end Shift
end GK
