import Coalition
import UnifiedProbe

/- Calibration of expected retained shares with independently selectable
   endpoint fractions. No claim about contract feasibility or physical identity. -/
namespace RetentionProbes
open Sol.Coalition Observer.DualReading Observer.UnifiedProbe Observer.Gravity
variable {I P : Type}

/-- The two conditional shares in each column lie between zero and a. -/
def Table (a : Real) (x : Prob -> I -> Real) : Prop :=
  Exists fun win : I -> Prob => Exists fun lose : I -> Prob =>
    And (forall i, And ((win i).val <= a) ((lose i).val <= a))
      (forall p i, x p i = retained p.val (win i).val (lose i).val)

theorem quantum (x : Prob -> I -> Real) : Table 1 x <-> QuantumTable x := by
  constructor
  . intro h
    refine h.elim fun win h => h.elim fun lose h => ?_
    refine Exists.intro (fun i => binary (win i) (lose i)) ?_
    intro D i
    have ends := binary_endpoints (win i) (lose i)
    rw [expectation, ends.1, ends.2, h.2]
    rfl
  intro h
  refine h.elim fun F hF => ?_
  refine Exists.intro (fun i => endpoint (F i) true)
    (Exists.intro (fun i => endpoint (F i) false) (And.intro ?_ ?_))
  . exact fun i => And.intro (endpoint (F i) true).property.2 (endpoint (F i) false).property.2
  intro p i
  have eq := hF (state p) i
  rw [expectation, parameter_state] at eq
  exact eq.symm

theorem gravity (T : P -> SymForm) (k L width : Real) (point : P)
    (hw : 0 < width) (x : Prob -> I -> Real) :
    Table 1 x <-> GravityTable T k L width x :=
  (quantum x).trans (same_tables T k L width point hw x).symm

private theorem scale_table {a : Real} (ha : 0 < a) (cap : a <= 1)
    (x : Prob -> I -> Real) :
    Table a x <-> Exists fun y => And (Table 1 y) (x = fun p i => a * y p i) := by
  constructor
  . intro h
    refine h.elim fun win h => h.elim fun lose h => ?_
    let normalize (b : Prob) (hb : b.val <= a) : Prob :=
      Subtype.mk (b.val / a) (And.intro (div_nonneg b.property.1 ha.le) ((div_le_one ha).mpr hb))
    refine Exists.intro (fun p i => x p i / a) (And.intro ?_ ?_)
    . refine Exists.intro (fun i => normalize (win i) (h.1 i).1)
        (Exists.intro (fun i => normalize (lose i) (h.1 i).2) (And.intro ?_ ?_))
      . exact fun i => And.intro (normalize _ (h.1 i).1).property.2 (normalize _ (h.1 i).2).property.2
      intro p i
      simp only [h.2, normalize, retained]
      ring
    funext p i
    field_simp
  intro h
  refine h.elim fun y hy => hy.1.elim fun win h => h.elim fun lose h => ?_
  have bound (b : Prob) : a * b.val <= a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left b.property.2 ha.le
  let shrink (b : Prob) : Prob :=
    Subtype.mk (a * b.val) (And.intro (mul_nonneg ha.le b.property.1) ((bound b).trans cap))
  refine Exists.intro (fun i => shrink (win i))
    (Exists.intro (fun i => shrink (lose i)) (And.intro ?_ ?_))
  . exact fun i => And.intro (bound _) (bound _)
  intro p i
  simp only [hy.2, h.2, shrink, retained]
  ring

/-- Scaling preserves common-report ambiguity when noise scales with the table. -/
private theorem scale_within {a : Real} (ha : 0 < a) (x : Prob -> I -> Real) (e r : Real) :
    Within (fun p i => a * x p i) Subtype.val (fun _ => e) r <->
    Within x Subtype.val (fun _ => e/a) r := by
  have eq (u v : Prob) (i j : I) :
      (a*x u i - a*x v i) - (a*x u j - a*x v j) <= 2*(e+e) <->
      (x u i - x v i) - (x u j - x v j) <= 2*(e/a+e/a) := by
    have cancel : a * (e / a) = e := by field_simp
    conv_rhs => rw [<- mul_le_mul_iff_of_pos_left ha]
    simp only [mul_sub, mul_add, mul_left_comm a 2, cancel]
  rw [radius_iff, radius_iff]
  simp only [Observer.DualReading.overlap, eq]

/-- Two distinct columns suffice, and extra columns cannot improve this
    worst-case guarantee. Each report has one arbitrary shared offset. -/
theorem capped_optimum (i j : I) (ne : Ne i j) {a e r : Real}
    (ha : 0 < a) (cap : a <= 1) (he : 0 <= e) :
    achievable (Table (I := I) a) e r <-> Or (1 <= 2*r) (e <= a*r) := by
  have eq : e/a <= r <-> e <= a*r := by
    conv_lhs => rw [<- mul_le_mul_iff_of_pos_left ha]
    rw [show a * (e/a) = e by field_simp]
  rw [<- eq, <- optimum i j ne (e/a) r (div_nonneg he ha.le)]
  constructor
  . intro h
    refine h.elim fun x hx => ((scale_table ha cap x).mp hx.1).elim fun y hy => ?_
    refine Exists.intro y (And.intro ((quantum y).mp hy.1) ?_)
    exact (scale_within ha y e r).mp (by rw [<- hy.2]; exact hx.2)
  intro h
  refine h.elim fun y hy => Exists.intro (fun p i => a * y p i) (And.intro ?_ ?_)
  . exact (scale_table ha cap _).mpr (Exists.intro y (And.intro ((quantum y).mpr hy.1) rfl))
  exact (scale_within ha y e r).mpr hy.2

#print axioms quantum
#print axioms gravity
#print axioms capped_optimum
end RetentionProbes

