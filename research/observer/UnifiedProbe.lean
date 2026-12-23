import DualReading

/-! Calibrated probes on two one-parameter families.
The gravity model is algebraic, at fixed source and coupling. We supply
a finite range for its constant and calibrate each contraction to [0,1].
The quantum model fixes the product readings of two rebits. All binary
effects are allowed. The comparison concerns expectation tables only. -/
set_option autoImplicit false
noncomputable section
namespace Observer.UnifiedProbe
open Observer.Gravity Observer.Recovery Observer.DualReading
open QuantumInfo QuantumInfo.Pair Matrix

variable {P I : Type}

/-- The entire set of normalized states compatible with these nine products. -/
abbrev Fiber := {D : PairOp // products D (data (rho true))}

/-- Positivity of both outcomes of a binary measurement. -/
abbrev Binary := {F : PairOp // F.PosSemidef /\ (1 - F).PosSemidef}

private theorem projected {A : PairOp} (h : A.PosSemidef) (b : Bool) :
    0 <= trace (A * effect b) := by
  have t := (h.mul_mul_conjTranspose_same (effect b)).trace_nonneg
  rw [(effect_positive b).isHermitian.eq, trace_mul_cycle, effect_squared,
    trace_mul_comm] at t
  exact t

def parameter (D : Fiber) : Prob :=
  Subtype.mk (trace (D.val * effect true)) (And.intro (projected D.property.1 true) (by
    have eq := congrArg (fun A => trace (D.val * A)) complete
    simp only [mul_add, trace_add, mul_one, D.property.2.1] at eq
    linarith only [eq, projected D.property.1 false]))

def state (p : Prob) : Fiber :=
  Subtype.mk (mixture p.val) (hidden _ p.property.1 p.property.2).1

theorem parameter_state (p : Prob) : parameter (state p) = p :=
  Subtype.ext (hidden _ p.property.1 p.property.2).2

/-- The mixtures exhaust the fiber of these fixed product readings. -/
theorem state_parameter (D : Fiber) : state (parameter D) = D := by
  apply Subtype.ext
  have h := (state (parameter D)).property
  apply recover _ _ h.1 D.property.1 h.2.1 D.property.2.1
  . rw [h.2.2, D.property.2.2]
    intros
    rfl
  exact congrArg Subtype.val (parameter_state (parameter D))

def endpoint (F : Binary) (b : Bool) : Prob :=
  let h : forall A : PairOp, A.PosSemidef -> 0 <= trace (rho b * A) := by
    intro A pos
    rw [rho, smul_mul_assoc, trace_smul, smul_eq_mul, trace_mul_comm]
    exact mul_nonneg (by norm_num) (projected pos b)
  Subtype.mk (trace (rho b * F.val)) (And.intro (h _ F.property.1) (by
    have t := h _ F.property.2
    rw [mul_sub, trace_sub, mul_one, rho_normalized] at t
    exact sub_nonneg.mp t))

def response (a b p : Prob) := p.val * a.val + (1-p.val) * b.val

theorem expectation (F : Binary) (D : Fiber) :
    trace (D.val * F.val) = response (endpoint F true) (endpoint F false) (parameter D) := by
  conv_lhs => rw [<- state_parameter D]
  simp only [state, mixture, add_mul, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
  rfl

/-- Measure the distinguishing projectors and randomize the output using
the supplied endpoint probabilities. -/
def binary (a b : Prob) : Binary :=
  Subtype.mk (HSMul.hSMul a.val (effect true) + HSMul.hSMul b.val (effect false))
    (And.intro (((effect_positive true).smul a.property.1).add
      ((effect_positive false).smul b.property.1)) (by
        have h := ((effect_positive true).smul (sub_nonneg.mpr a.property.2)).add
          ((effect_positive false).smul (sub_nonneg.mpr b.property.2))
        rw [<- complete, add_sub_add_comm]
        simpa only [sub_smul, one_smul] using h))

theorem binary_endpoints (a b : Prob) :
    endpoint (binary a b) true = a /\ endpoint (binary a b) false = b := by
  constructor <;> apply Subtype.ext <;>
    simp [endpoint, binary, mul_add, trace_add, trace_smul, joint_statistics]


/-- Known baseline and setting. Exactly the endpoint bounds needed for
the calibrated signal to stay inside [0,1] are imposed. -/
structure Probe (P : Type) where
  setting : Setting P
  low : Prob
  bound : 0 <= low.val + weight setting /\ low.val + weight setting <= 1

def high (a : Probe P) : Prob := Subtype.mk _ a.bound

/-- The difference of two squares realizes any required signed contrast. -/
def probeAt (point : P) (a b : Prob) : Probe P where
  setting := Setting.mk point ((1 + (a.val-b.val))/2) ((1 - (a.val-b.val))/2) 0 0
  low := b
  bound := by
    dsimp [weight, metric]
    constructor <;> linarith only [a.property]

theorem high_probeAt (point : P) (a b : Prob) : high (probeAt point a b) = a := by
  apply Subtype.ext
  dsimp [high, probeAt, weight, metric]
  ring

/-- Subtract the predicted contraction at the lower endpoint, divide by
the specified interval width, then add the chosen baseline. -/
def calibrated (T : P -> SymForm) (k L width : Real) (R : P -> SymForm) (a : Probe P) :=
  (readAt R a.setting - (k * sourceAt T a.setting + L * weight a.setting)) /
    width + a.low.val

variable (T : P -> SymForm) (k L width : Real)

theorem contraction (hw : 0 < width) (p : Prob) {R : P -> SymForm}
    (sol : Solves R T k (L + width*p.val)) (a : Probe P) :
    calibrated T k L width R a = response (high a) a.low p := by
  unfold calibrated
  rw [reading sol]
  dsimp [response, high]
  field_simp
  ring

/-- The table covers every solution in the chosen interval. -/
def GravityTable (x : Prob -> I -> Real) :=
  Exists fun a : I -> Probe P => forall (p : Prob) R,
    Solves R T k (L + width*p.val) -> forall i, calibrated T k L width R (a i) = x p i

/-- The table covers every compatible state, using one fixed effect per column. -/
def QuantumTable (x : Prob -> I -> Real) :=
  Exists fun F : I -> Binary => forall (D : Fiber) i,
    trace (D.val * (F i).val) = x (parameter D) i

/-- Complete equality of attainable tables, including infinite designs.
A predicate on the whole table may couple errors or reports across probes. -/
theorem same_tables (point : P) (hw : 0 < width) (x : Prob -> I -> Real) :
    GravityTable T k L width x <-> QuantumTable x := by
  constructor
  . intro h
    cases h; rename_i a ha
    refine Exists.intro (fun i => binary (high (a i)) (a i).low) ?_
    intro D i
    cases realize T k (L + width*(parameter D).val); rename_i R sol
    have ends := binary_endpoints (high (a i)) (a i).low
    rw [expectation, ends.1, ends.2, <- ha (parameter D) R sol i,
      contraction T k L width hw _ sol]
  intro h
  cases h; rename_i F hF
  refine Exists.intro (fun i => probeAt point (endpoint (F i) true) (endpoint (F i) false)) ?_
  intro p R sol i
  have eq := hF (state p) i
  rw [expectation, parameter_state] at eq
  rw [contraction T k L width hw p sol, high_probeAt]
  exact eq

/-- The best accuracy achievable by choosing a table and a decoder.
As in DualReading, each report may have its own arbitrary common bias. -/
def achievable (design : (Prob -> I -> Real) -> Prop) (e r : Real) :=
  Exists fun x => design x /\ Within x Subtype.val (fun _ => e) r

/-- Even infinitely many binary probes cannot beat the noise radius
below the half-range cutoff. Two complementary probes attain the bound. -/
theorem optimum (i j : I) (ne : Ne i j) (e r : Real) (he : 0 <= e) :
    achievable (QuantumTable (I := I)) e r <-> 1 <= 2*r \/ e <= r := by
  classical
  let zero : Prob := Subtype.mk 0 (by norm_num)
  let one : Prob := Subtype.mk 1 (by norm_num)
  constructor
  . intro h
    cases h; rename_i x hx
    cases hx.1; rename_i F hF
    let d := min 1 (2*e)
    have hd : 0 <= d := le_min (by norm_num) (by linarith)
    let p : Prob := Subtype.mk d (And.intro hd (min_le_left _ _))
    have bounds (t : I) : abs (x p t - x zero t) <= 2*e := by
      have eq (q : Prob) := hF (state q) t
      simp only [expectation, parameter_state] at eq
      rw [<- eq p, <- eq zero]
      dsimp only [response, p, zero]
      have a := (endpoint (F t) true).property
      have b := (endpoint (F t) false).property
      apply abs_le.mpr
      constructor <;> nlinarith only [min_le_right 1 (2*e), hd, a, b]
    have lower := (radius_iff _ _ _ _).mp hx.2 p zero
      ((Observer.DualReading.overlap _ _ _).mpr (by
        intro s t
        linarith only [abs_le.mp (bounds s), abs_le.mp (bounds t)]))
    change d - 0 <= 2*r at lower
    rw [sub_zero] at lower
    exact (min_le_iff.mp lower).imp_right (by intro h; linarith only [h])
  intro h
  let x (p : Prob) (t : I) := if t = i then p.val else 1-p.val
  refine Exists.intro x (And.intro ?_ ?_)
  . refine Exists.intro (fun t => if t = i then binary one zero else binary zero one) ?_
    intro D t
    dsimp only
    by_cases ht : t = i
    . rw [if_pos ht, expectation, (binary_endpoints one zero).1,
        (binary_endpoints one zero).2]
      simp [x, ht, response, zero, one]
    rw [if_neg ht, expectation, (binary_endpoints zero one).1,
      (binary_endpoints zero one).2]
    simp [x, ht, response, zero, one]
  cases h with
  | inl half =>
    refine Exists.intro (fun _ => 1/2) ?_
    intro p _ _
    exact abs_le.mpr (And.intro (by linarith [p.property]) (by linarith [p.property]))
  | inr noise =>
    refine Exists.intro (fun y => (1 + y i - y j)/2) ?_
    intro p y fit
    cases fit; rename_i b hb
    have a := abs_le.mp (hb i)
    have c := abs_le.mp (hb j)
    simp only [x, if_pos rfl, if_neg (Ne.symm ne)] at a c
    apply abs_le.mpr
    constructor <;> linarith only [a, c, noise]

theorem gravity_optimum (point : P) (hw : 0 < width)
    (i j : I) (ne : Ne i j) (e r : Real) (he : 0 <= e) :
    achievable (GravityTable (I := I) T k L width) e r <-> 1 <= 2*r \/ e <= r := by
  rw [<- optimum i j ne e r he]
  unfold achievable
  simp only [same_tables T k L width point hw]

end Observer.UnifiedProbe
