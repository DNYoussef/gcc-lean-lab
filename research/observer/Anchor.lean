import Conservation

/-! Compare solutions in fixed (+---) orthonormal coordinates, at the same
source and coupling. A reading is a quadratic contraction, with no model
of how an instrument would obtain it. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity

variable {P : Type} {R S T : P -> SymForm} {k L M : Real}

/-- The equation concluded by conserved_equation, with constant L. -/
def Solves (R T : P -> SymForm) (k L : Real) : Prop :=
  forall p t x y z,
    (R p).q t x y z - halfTrace R p * metric t x y z + L * metric t x y z =
      k * (T p).q t x y z

/-- Trace reversal in four dimensions flips the sign of a metric term. -/
theorem transfer (h : Solves R T k L) (s : Solves S T k M)
    (p : P) (t x y z : Real) :
    (R p).q t x y z - (S p).q t x y z = (L - M) * metric t x y z := by
  have eq := fun a b c d => (h p a b c d).trans (s p a b c d).symm
  have ht := eq 1 0 0 0
  have hx := eq 0 1 0 0
  have hy := eq 0 0 1 0
  have hz := eq 0 0 0 1
  have tr : halfTrace R p - halfTrace S p = 2 * (L - M) := by
    norm_num [SymForm.q, metric, halfTrace] at ht hx hy hz
    unfold halfTrace
    linarith only [ht, hx, hy, hz]
  linarith only [eq t x y z, congrArg (fun a => a * metric t x y z) tr]

/-- Differences of normalized readings survive even without an anchor. -/
theorem relative (h : Solves R T k L) (s : Solves S T k M)
    (p q : P) (t x y z a b c d : Real)
    (hp : Not (metric t x y z = 0)) (hq : Not (metric a b c d = 0)) :
    (R p).q t x y z / metric t x y z - (R q).q a b c d / metric a b c d =
    (S p).q t x y z / metric t x y z - (S q).q a b c d / metric a b c d := by
  have e := (div_eq_iff hp).mpr (transfer h s p t x y z)
  have f := (div_eq_iff hq).mpr (transfer h s q a b c d)
  rw [sub_div] at e f
  linarith only [e, f]

theorem shifted_solution (h : Solves R T k L) (c : Real) :
    Exists fun S => Solves S T k (L + c) := by
  let S := fun p => { R p with
    tt := (R p).tt + c
    xx := (R p).xx - c
    yy := (R p).yy - c
    zz := (R p).zz - c }
  refine Exists.intro S ?_
  intro p t x y z
  rw [<- h p t x y z]
  dsimp [S, halfTrace, SymForm.q, metric]
  ring

/-- A single reading identifies all contractions and the constant among
solutions exactly when the chosen direction is non-null. -/
theorem identifies_iff (h : Solves R T k L) (p : P) (t x y z : Real) :
    (forall S M, Solves S T k M -> (R p).q t x y z = (S p).q t x y z ->
      field R = field S /\ L = M) <-> Not (metric t x y z = 0) := by
  constructor
  . intro identifies hn
    apply Exists.elim (shifted_solution h 1)
    intro S s
    have e := transfer h s p t x y z
    rw [hn, mul_zero] at e
    have bad := (identifies S _ s (sub_eq_zero.mp e)).2
    linarith only [bad]
  . intro hn S M s same
    have e := transfer h s p t x y z
    rw [same, sub_self] at e
    have lm := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right hn)
    refine And.intro ?_ lm
    funext q a b c d
    apply sub_eq_zero.mp
    change (R q).q a b c d - (S q).q a b c d = 0
    rw [transfer h s, lm, sub_self, zero_mul]

end Observer.Gravity

#print axioms Observer.Gravity.transfer
#print axioms Observer.Gravity.relative
#print axioms Observer.Gravity.shifted_solution
#print axioms Observer.Gravity.identifies_iff
