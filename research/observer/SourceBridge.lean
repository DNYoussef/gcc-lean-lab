import GravityAccess
import CopyProbe
import SequentialProbe

/-! A finite-dimensional expectation source for the algebraic Einstein
equation. Only the source law is new input. No spacetime, dynamics,
quantum field, or causal propagation is constructed here. -/
set_option autoImplicit false
noncomputable section
namespace Observer.SourceBridge
open Observer.Gravity Observer.UnifiedProbe Observer.Recovery
open QuantumInfo QuantumInfo.Pair Matrix

variable {P : Type} {T : Fiber -> P -> SymForm} {F : Setting P -> PairOp}
  {R S : P -> SymForm} {k L M : Real} {D E : Fiber}

/-- Contracting a specified source returns an expectation of a specified
matrix. The existence of this constitutive law is an assumption. -/
def Source (T : Fiber -> P -> SymForm) (F : Setting P -> PairOp) :=
  forall D a, readAt (T D) a = trace (D.val * F a)

def signal (F : Setting P -> PairOp) (a : Setting P) := trace (K * F a)

/-- The only state-dependent part of any expectation on the fixed fiber. -/
theorem contrast (law : Source T F) (D E : Fiber) (a : Setting P) :
    2 * (readAt (T D) a - readAt (T E) a) =
      ((parameter D).val - (parameter E).val) * signal F a := by
  cases discrepancy D.val E.val D.property.1 E.property.1 (by
    intro i j
    rw [D.property.2.2, E.property.2.2])
  rename_i c h
  have eq := h.2
  have hc := eq (effect true)
  rw [joint_response] at hc
  change (parameter D).val - (parameter E).val = c * 2 at hc
  rw [law D, law E, eq, hc, signal]
  ring

theorem product_zero (F : Setting P -> PairOp) (a : Setting P)
    (A B : Rebit) (sym : A.IsSymm)
    (h : F a = kroneckerMap (fun x y => x*y) A B) : signal F a = 0 := by
  have zero : trace (J * A) = 0 := by
    simp [trace, mul_apply, J, sym.apply true false]
  rw [signal, h, K, <- mul_kronecker_mul, trace_kronecker, zero, zero_mul]

theorem null_contrast (law : Source T F) (h : Solves R (T D) k L)
    (g : Solves S (T E) k M) (a : Setting P) (null : weight a = 0) :
    2 * (readAt R a - readAt S a) =
      k * ((parameter D).val - (parameter E).val) * signal F a := by
  rw [reading h, reading g, sourceAt, sourceAt, null]
  linear_combination k * contrast law D E a

/-- A fixed null direction with a signal identifies the entire quantum state.
One further non-null reading then fixes the previously free metric term. -/
theorem joint_recovery (law : Source T F) (h : Solves R (T D) k L)
    (g : Solves S (T E) k M) (hk : Ne k 0)
    (a b : Setting P) (na : weight a = 0) (nb : Ne (weight b) 0)
    (s : Ne (signal F a) 0) (ha : readAt R a = readAt S a)
    (hb : readAt R b = readAt S b) : D = E /\ L = M := by
  have eq := null_contrast law h g a na
  rw [ha, sub_self, mul_zero] at eq
  have p : parameter D = parameter E := by
    apply Subtype.ext
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right s)).resolve_left hk)
  have same : D = E := by rw [<- state_parameter D, <- state_parameter E, p]
  subst E
  rw [reading h, reading g] at hb
  have hh := add_left_cancel hb
  have z : (L - M) * weight b = 0 := by rw [sub_mul, hh, sub_self]
  exact And.intro rfl (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nb))

/-- If no null direction carries the hidden signal, the source difference
must be pointwise proportional to the metric. -/
theorem null_kernel (law : Source T F)
    (blind : forall a, weight a = 0 -> signal F a = 0) (D E : Fiber) :
    Exists fun f : P -> Real => field (T D) - field (T E) = scale f := by
  have atPoint (p : P) := (criterion (T D p) (T E p) 1).mp
    ((all_null_iff (T D p) (T E p) 1).mp (by
      intro t x y z hn
      let a := Setting.mk p t x y z
      have eq := contrast law D E a
      rw [blind a hn, mul_zero] at eq
      change 2 * ((T D p).q t x y z - (T E p).q t x y z) = 0 at eq
      linarith))
  refine Exists.intro (fun p => Classical.choose (atPoint p)) ?_
  funext p t x y z
  simpa only [field, Pi.sub_apply, scale, one_mul] using
    Classical.choose_spec (atPoint p) t x y z

/-- If every null contraction is blind to the state difference, connectedness
and conservation allow a shift in the cosmological coefficient to compensate
the change of state. Even the full Ricci field then
fails to distinguish states if this coefficient is unknown. -/
theorem absorb {W : Type} [AddCommGroup W] [Module Real W]
    (law : Source T F) (blind : forall a, weight a = 0 -> signal F a = 0)
    (div : LinearMap (RingHom.id Real) (Evaluations P) W)
    (connected : forall f, div (scale f) = 0 -> Exists fun c => forall p, f p = c)
    (conserved : forall d, div (field (T d)) = 0)
    (h : Solves R (T D) k L) (E : Fiber) :
    Exists fun M => Solves R (T E) k M := by
  cases null_kernel law blind D E
  rename_i f eq
  cases connected f (by
    rw [<- eq, map_sub, conserved, conserved, sub_zero])
  rename_i c fix
  refine Exists.intro (L - k*c) ?_
  intro p t x y z
  have e := congrFun (congrFun (congrFun (congrFun (congrFun eq p) t) x) y) z
  change (T D p).q t x y z - (T E p).q t x y z = f p * metric t x y z at e
  rw [fix] at e
  linear_combination h p t x y z + k * e

/-- A worked source law. Density is the joint expectation, pressure is w
times density. This is a postulate in one fixed rest frame. -/
def fluid (w : Real) (D : Fiber) (_ : P) : SymForm :=
  let d := (parameter D).val
  SymForm.mk d 0 0 0 (w*d) (w*d) (w*d) 0 0 0

def fluidOp (w : Real) (a : Setting P) : PairOp :=
  HSMul.hSMul (a.t^2 + w * (a.x^2 + a.y^2 + a.z^2)) (effect true)

theorem fluid_source (w : Real) : Source (P := P) (fluid w) (fluidOp w) := by
  intro D a
  rw [fluidOp, Matrix.mul_smul, trace_smul, smul_eq_mul]
  unfold readAt fluid SymForm.q parameter
  dsimp only
  ring

def ray (p : P) : Setting P := Setting.mk p 1 1 0 0

theorem ray_null (p : P) : weight (ray p) = 0 := by
  norm_num [ray, weight, metric]

theorem fluid_signal (w : Real) (a : Setting P) :
    signal (fluidOp w) a = 2 * (a.t^2 + w * (a.x^2 + a.y^2 + a.z^2)) := by
  rw [signal, fluidOp, Matrix.mul_smul, trace_smul, smul_eq_mul, joint_response, mul_comm]

/-- In this law a single fixed null ray sees the hidden population except
at vacuum pressure. At that pressure the whole light cone is blind. -/
theorem vacuum_iff (p : P) (w : Real) :
    (forall a : Setting P, weight a = 0 -> signal (fluidOp w) a = 0) <-> w = -1 := by
  constructor
  . intro blind
    have h := blind (ray p) (ray_null p)
    rw [fluid_signal] at h
    norm_num [ray] at h
    linarith
  . intro hw a ha
    rw [fluid_signal, hw]
    unfold weight metric at ha
    linarith

theorem fluid_response (p : P) (w : Real)
    (h : Solves R (fluid w D) k L) :
    readAt R (ray p) = k * (1+w) * (parameter D).val := by
  rw [reading h, sourceAt, ray_null]
  simp only [readAt, ray, fluid, SymForm.q]
  ring

/-- A bound on the distance between any two compatible parameters. With
positive error and fixed nonzero coupling, the upper bound after division
grows as the nonzero signal magnitude falls. -/
theorem precision (law : Source T F) (h : Solves R (T D) k L)
    (g : Solves S (T E) k M) (a : Setting P) (null : weight a = 0)
    (y e : Real) (u : abs (readAt R a - y) <= e) (v : abs (readAt S a - y) <= e) :
    abs (k * signal F a) * abs ((parameter D).val - (parameter E).val) <= 4*e := by
  rw [<- abs_mul, mul_right_comm, <- null_contrast law h g a null]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp u, abs_le.mp v]

/-- A choice of two states undistinguished by all the finite separated
copy experiments. The variable readout is evaluated for the two
corresponding solutions. -/
theorem sign_test (law : Source T F) (hk : Ne k 0)
    (h : Solves R (T D) k L) (g : Solves S (T E) k M)
    (opposite : (parameter D).val + (parameter E).val = 1)
    (distinct : Ne (parameter D).val (parameter E).val)
    (a : Setting P) (ha : weight a = 0) :
    CopyProbe.agrees D.val E.val /\
      (readAt R a = readAt S a <-> signal F a = 0) := by
  refine And.intro ((CopyProbe.fiber_iff D E).mpr (Or.inr opposite)) ?_
  have v := null_contrast law h g a ha
  constructor
  . intro eq
    rw [eq, sub_self, mul_zero] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (mul_ne_zero hk (sub_ne_zero.mpr distinct))
  intro zero
  rw [zero, mul_zero] at v
  linarith

/-- Measuring and discarding the first bit cuts the null response change
in half compared with swapping the two opposite states. All fields use
the same source law. This is a comparison between algebraic solutions,
not a propagation law between laboratories. -/
theorem half_change {U : P -> SymForm} {N : Real} {B : Fiber}
    (law : Source T F) (h : Solves R (T D) k L) (g : Solves S (T E) k M)
    (u : Solves U (T B) k N)
    (opposite : (parameter D).val + (parameter E).val = 1)
    (inserted : B.val = SequentialProbe.forgetBit D.val)
    (a : Setting P) (ha : weight a = 0) :
    2 * (readAt R a - readAt U a) = readAt R a - readAt S a := by
  have b : (parameter B).val = 1/2 := by
    change trace (B.val * effect true) = 1/2
    rw [inserted, SequentialProbe.after]
  have x := null_contrast law h u a ha
  have y := null_contrast law h g a ha
  rw [b] at x
  rw [show (parameter E).val = 1 - (parameter D).val by linarith only [opposite]] at y
  linarith only [x,y]

/-- Locality test. If the recorded contraction cannot depend on the
choice to insert this distant, outcome-discarded measurement, it cannot
resolve the sign either. The premise is a restriction on a proposed
instrument. No assumption of locality is inferred from the equations. -/
theorem remote_limit {U : P -> SymForm} {N : Real} {B : Fiber}
    (law : Source T F) (h : Solves R (T D) k L) (g : Solves S (T E) k M)
    (u : Solves U (T B) k N)
    (opposite : (parameter D).val + (parameter E).val = 1)
    (inserted : B.val = SequentialProbe.forgetBit D.val)
    (a : Setting P) (ha : weight a = 0)
    (independent : readAt R a = readAt U a) :
    CopyProbe.agrees D.val E.val /\ readAt R a = readAt S a := by
  refine And.intro ((CopyProbe.fiber_iff D E).mpr (Or.inr opposite)) ?_
  linarith only [independent, half_change law h g u opposite inserted a ha]

def rest (p : P) : Setting P := Setting.mk p 1 0 0 0

/-- Two differently moving observers see the null response times the
squared spatial component of the moving unit four-velocity. Both the
unknown metric term and an arbitrary common instrument offset cancel. -/
theorem motion (p : P) (w t x bias : Real) (unit : t^2 - x^2 = 1)
    (h : Solves R (fluid w D) k L) :
    (readAt R (Setting.mk p t x 0 0) + bias) - (readAt R (rest p) + bias) =
      x^2 * readAt R (ray p) := by
  have hu : weight (Setting.mk p t x 0 0) = weight (rest p) := by
    simpa [weight, metric, rest] using unit
  rw [add_sub_add_right_eq_sub, change_reading h _ _ hu, fluid_response p w h,
    sourceAt, sourceAt, hu]
  simp only [readAt, rest, SymForm.q, fluid]
  rw [show t^2 = 1 + x^2 by linarith only [unit]]
  ring

/-- A noiseless moving/rest pair recovers the state with an unknown
cosmological coefficient, even with unrelated biases across worlds. -/
theorem motion_recovers (p : P) (w t x b c : Real) (unit : t^2 - x^2 = 1)
    (hx : Ne x 0) (hk : Ne k 0) (hw : Ne (1+w) 0)
    (h : Solves R (fluid w D) k L) (g : Solves S (fluid w E) k M)
    (moving : readAt R (Setting.mk p t x 0 0) + b =
      readAt S (Setting.mk p t x 0 0) + c)
    (still : readAt R (rest p) + b = readAt S (rest p) + c) :
    D = E := by
  have lhs := motion p w t x b unit h
  rw [moving, still, motion p w t x c unit g,
      fluid_response p w g, fluid_response p w h] at lhs
  have z : x^2 * (k * (1+w)) * ((parameter D).val - (parameter E).val) = 0 := by
    linarith only [lhs]
  have eq : parameter D = parameter E :=
    Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hx) (mul_ne_zero hk hw))))
  rw [<- state_parameter D, <- state_parameter E, eq]

/-- Exact compatibility with the two readings, including a possible
difference d between calibration offsets. One can sift an archived pair
without assigning a probability distribution to the errors. -/
theorem motion_iff (p : P) (w t x e d : Real) (unit : t^2 - x^2 = 1)
    (he : 0 <= e) (hd : 0 <= d) (h : Solves R (fluid w D) k L)
    (y : Bool -> Real) :
    GravityAccess.Report
      (fun i => if i then readAt R (Setting.mk p t x 0 0) else readAt R (rest p))
      y e d <->
    abs ((y true - y false) - x^2 * (k * (1+w) * (parameter D).val)) <= 2*e + d := by
  rw [GravityAccess.report_iff _ _ _ _ he hd, <- fluid_response p w h,
      <- motion p w t x 0 unit h]
  simp only [add_zero]
  constructor
  . intro fit
    cases fit; rename_i b hb
    have a := abs_le.mp (hb true)
    have c := abs_le.mp (hb false)
    simp only [if_true, Bool.false_eq_true, if_false] at a c
    apply abs_le.mpr
    constructor <;> linarith only [a, c]
  intro bound
  refine Exists.intro ((y true - readAt R (Setting.mk p t x 0 0) +
    (y false - readAt R (rest p))) / 2) ?_
  intro i
  cases i <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
    apply abs_le.mpr <;> constructor <;> linarith only [abs_le.mp bound]

end Observer.SourceBridge
