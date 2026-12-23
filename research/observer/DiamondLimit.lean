import Anchor

/-! Jacobson, arXiv:1505.04753v4, (16), (19)-(23).
Four-dimensional leading first variations at fixed volume. We take the
plus sign of X inside (23) literally. See arXiv:1812.01596, footnote 28. -/
set_option autoImplicit false
noncomputable section
namespace Observer.DiamondLimit
open Observer.Gravity

/-- The rest frame, opposite axial boosts and one boost per spatial plane. -/
def ten (F : Real -> Real -> Real -> Real -> Prop) : Prop :=
  F 1 0 0 0 /\
  F (5/3) (4/3) 0 0 /\ F (5/3) (-4/3) 0 0 /\
  F (5/3) 0 (4/3) 0 /\ F (5/3) 0 (-4/3) 0 /\
  F (5/3) 0 0 (4/3) /\ F (5/3) 0 0 (-4/3) /\
  F 3 2 2 0 /\ F 3 2 0 2 /\ F 3 0 2 2

theorem sample {F : Real -> Real -> Real -> Real -> Prop}
    (all : forall t x y z, metric t x y z = 1 -> F t x y z) : ten F := by
  unfold ten
  repeat' apply And.intro
  all_goals apply all; norm_num [metric]

/- An offset shared by unit observers cancels in the null equations. -/
set_option maxHeartbeats 1600000 in
theorem to_nine (R T : SymForm) (k c : Real)
    (h : ten (fun t x y z => R.q t x y z - k * T.q t x y z = c)) :
    nine (fun t x y z => R.q t x y z = k * T.q t x y z) := by
  unfold ten at h
  have a := h.1
  have b := h.2.1
  have d := h.2.2.1
  have e := h.2.2.2.1
  have f := h.2.2.2.2.1
  have g := h.2.2.2.2.2.1
  have i := h.2.2.2.2.2.2.1
  have j := h.2.2.2.2.2.2.2.1
  have m := h.2.2.2.2.2.2.2.2.1
  have n := h.2.2.2.2.2.2.2.2.2
  clear h
  norm_num [SymForm.q] at *
  unfold nine
  repeat' apply And.intro
  all_goals norm_num [SymForm.q]
  . linarith only [a,b,d]
  . linarith only [a,b,d]
  . linarith only [a,e,f]
  . linarith only [a,e,f]
  . linarith only [a,g,i]
  . linarith only [a,g,i]
  . linarith only [a,b,d,e,f,j]
  . linarith only [a,b,d,g,i,m]
  . linarith only [a,e,f,g,i,n]

theorem sign_check (G T ref k X : Real) (stationary : G - ref = k * (T + X)) :
    G - ref = k * (T - X) <-> k * X = 0 := by
  constructor <;> intro h <;> linarith

/-- Leading area and modular energy variations share the same weight w.
Here G and T are unit timelike contractions, ref is vacuum G00. -/
def first (w eta beta ref X G T : Real) :=
  eta * (-(w * (G - ref))) + beta * (w * (T + X))

theorem first_iff (w eta beta ref X G T : Real) (hw : 0 < w) (he : 0 < eta) :
    first w eta beta ref X G T = 0 <->
    G - beta / eta * T = ref + beta / eta * X := by
  have calibration : eta * (beta / eta) = beta := by
    rw [mul_comm]
    exact ((div_eq_iff he.ne').mp rfl).symm
  have factor : first w eta beta ref X G T =
      (w * eta) * (ref + beta / eta * X - (G - beta / eta * T)) := by
    unfold first
    linarith only [congrArg (fun a => a * (w * (T + X))) calibration]
  rw [factor,mul_eq_zero, or_iff_right (mul_pos hw he).ne', sub_eq_zero, eq_comm]

/-- A shift in X is invisible if the reference can compensate for it. -/
theorem offset (w eta beta ref X G T s : Real) (he : 0 < eta) :
    first w eta beta (ref - beta / eta * s) (X + s) G T =
      first w eta beta ref X G T := by
  have calibration : beta / eta * eta = beta := ((div_eq_iff he.ne').mp rfl).symm
  unfold first
  linarith only [congrArg (fun a => a * (w * s)) calibration]

variable {P I : Type} (R T : P -> SymForm) (w : I -> Real) (eta beta : Real)
  (ref X : P -> I -> Real)

/-- i can index different radii. Neither scalar may vary by boost. -/
def stationary (p : P) (i : I) (t x y z : Real) : Prop :=
  first (w i) eta beta (ref p i) (X p i)
    ((R p).q t x y z - halfTrace R p) ((T p).q t x y z) = 0

theorem conserved_iff [Nonempty I] {W : Type} [AddCommGroup W] [Module Real W]
    (hw : forall i, 0 < w i) (he : 0 < eta)
    (div : LinearMap (RingHom.id Real) (Evaluations P) W)
    (grad : LinearMap (RingHom.id Real) (P -> Real) W)
    (compat : forall f, div (scale f) = grad f)
    (connected : forall f, grad f = 0 -> Exists fun c : Real => forall p, f p = c)
    (bianchi : div (field R) = grad (halfTrace R))
    (conserved : div (field T) = 0) :
    (forall p i, ten (stationary R T w eta beta ref X p i)) <->
    Exists fun L => Solves R T (beta / eta) L /\
      forall p i, ref p i + beta / eta * X p i = -L := by
  let k := beta / eta
  constructor
  . intro h
    have vals (p : P) (i : I) :
        ten (fun t x y z => (R p).q t x y z - k * (T p).q t x y z =
          halfTrace R p + (ref p i + k * X p i)) := by
      have iffAt (a b : Real) :
          first (w i) eta beta (ref p i) (X p i) (a - halfTrace R p) b = 0 <->
          a - k * b = halfTrace R p + (ref p i + k * X p i) := by
        rw [first_iff _ _ _ _ _ _ _ (hw i) he]
        unfold k
        constructor <;> intro eq <;> linarith
      simpa only [ten, stationary, iffAt] using h p i
    have sol := conserved_equation R T k div grad compat connected bianchi conserved
      (fun p => to_nine _ _ _ _ (vals p (Classical.arbitrary I)))
    cases sol
    rename_i L eq
    refine Exists.intro L (And.intro eq ?_)
    intro p i
    have clock := eq p 1 0 0 0
    norm_num [metric] at clock
    change ref p i + k * X p i = -L
    linarith only [clock, (vals p i).1]
  intro h
  cases h
  rename_i L hl
  intro p i
  apply sample
  intro t x y z unit
  unfold stationary
  rw [first_iff _ _ _ _ _ _ _ (hw i) he, hl.2 p i]
  have eq := hl.1 p t x y z
  rw [unit,mul_one,mul_one] at eq
  linarith only [eq]

end Observer.DiamondLimit
