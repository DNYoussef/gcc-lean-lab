import Calibration
import Discovery.Resistance

/-! A finite graph models comparisons of local constants. Its weighted
edge error is an input, not a consequence of the null tests. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity
open Discovery.Entropy
variable {P E : Type} {R T : P -> SymForm} {k : Real}

def localTests (R T : P -> SymForm) (k : Real) : Prop :=
  forall p, nine (fun t x y z => (R p).q t x y z = k * (T p).q t x y z)

/-- Infer the local constant from one unit time contraction. -/
def inferred (R T : P -> SymForm) (k : Real) (p : P) : Real :=
  readAt R (Setting.mk p 1 0 0 0) - k * sourceAt T (Setting.mk p 1 0 0 0)

private theorem time_value {L : Real} (p : P)
    (h : Solves (fun _ : Unit => R p) (fun _ : Unit => T p) k L) :
    inferred R T k p = L := by
  have e := reading h (Setting.mk () 1 0 0 0)
  norm_num [sourceAt, weight, metric, readAt, halfTrace] at e
  norm_num [inferred, sourceAt, weight, metric, readAt, halfTrace]
  linarith only [e]

theorem local_equation (h : localTests R T k) (p : P) (t x y z : Real) :
    (R p).q t x y z - halfTrace R p * metric t x y z +
      inferred R T k p * metric t x y z = k * (T p).q t x y z := by
  apply Exists.elim ((criterion (R p) (T p) k).mp (h p))
  intro c hc
  have s : Solves (fun _ : Unit => R p) (fun _ : Unit => T p) k (halfTrace R p - c) := by
    intro _ a b d e
    change (R p).q a b d e - halfTrace R p * metric a b d e +
      (halfTrace R p - c) * metric a b d e = k * (T p).q a b d e
    linarith only [hc a b d e]
  rw [time_value p s]
  exact s () t x y z

/-- No restrictions on the scalar field follow from the local tests alone. -/
theorem realize_inferred (T : P -> SymForm) (k : Real) (f : P -> Real) :
    Exists fun R => localTests R T k /\ inferred R T k = f := by
  let R := fun p => Classical.choose (realize T k (f p)) p
  have s := fun p => Classical.choose_spec (realize T k (f p))
  refine Exists.intro R (And.intro ?_ ?_)
  . intro p
    apply (all_null_iff (R p) (T p) k).mp
    intro t x y z hn
    have e := s p p t x y z
    rw [hn, mul_zero, mul_zero, sub_zero, add_zero] at e
    exact e
  . funext p
    apply time_value
    intro _ t x y z
    exact s p p t x y z

variable [Fintype E] {a b : E -> P} {w : E -> Real} {i j : P}

/-- The graph resistance is the best constant even when the only test
potentials allowed are those induced by locally fitting gravity fields. -/
theorem network_sharp (T : P -> SymForm) (k : Real)
    (hw : forall e, 0 <= w e) (path : Linked a b w i j) (ne : Ne i j) (r : Real) :
    (forall R, localTests R T k ->
      (inferred R T k i - inferred R T k j)^2 <= r * energy a b w (inferred R T k)) <->
    resistance a b w i j <= r := by
  rw [<- (resistance_spec hw path ne).2 r]
  constructor
  . intro bound f
    apply Exists.elim (realize_inferred T k f)
    intro R h
    rw [<- h.2]
    exact bound R h.1
  . exact fun bound R _ => bound (inferred R T k)

/-- Zero edge error on a connected network permits one global constant. -/
theorem network_equation (h : localTests R T k) (hw : forall e, 0 <= w e)
    (conn : Connected a b w) (zero : energy a b w (inferred R T k) = 0) (i : P) :
    Solves R T k (inferred R T k i) := by
  intro p t x y z
  apply Exists.elim (linked_bound hw (conn i p))
  intro r hr
  have d := hr.2 (inferred R T k)
  rw [zero, mul_zero] at d
  have e : inferred R T k i = inferred R T k p := by nlinarith only [d]
  rw [e]
  exact local_equation h p t x y z

/-- With no positive-weight path, even zero edge error permits incompatible
readings. No global solution for this field can have both values. -/
theorem network_cut (T : P -> SymForm) (k : Real)
    (hw : forall e, 0 <= w e) (gap : Not (Linked a b w i j)) :
    Exists fun R => localTests R T k /\ energy a b w (inferred R T k) = 0 /\
      inferred R T k i = 1 /\ inferred R T k j = 0 /\ Not (Exists fun L => Solves R T k L) := by
  apply Exists.elim (cut hw gap)
  intro f hf
  apply Exists.elim (realize_inferred T k f)
  intro R h
  refine Exists.intro R (And.intro h.1 ?_)
  rw [h.2]
  refine And.intro hf.2.2 (And.intro hf.1 (And.intro hf.2.1 ?_))
  intro s
  apply Exists.elim s
  intro L hl
  have same (p : P) : f p = L := by
    rw [<- h.2]
    apply time_value
    exact fun _ => hl p
  linarith only [same i, same j, hf.1, hf.2.1]

end Observer.Gravity

#print axioms Observer.Gravity.local_equation
#print axioms Observer.Gravity.realize_inferred
#print axioms Observer.Gravity.network_sharp
#print axioms Observer.Gravity.network_equation
#print axioms Observer.Gravity.network_cut
