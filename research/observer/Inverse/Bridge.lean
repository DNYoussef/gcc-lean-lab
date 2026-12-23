import Inverse.Timing
import Inverse.States
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Real.Irrational
/-! Encoding clock circulation into three-state experiments.
This is an explicit mathematical encoding, not a physical coupling. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Bridge
open Observer.MetricRecovery
variable {V : Type} {T U : V -> V -> Real}

def wave (w t : Real) : Complex := Complex.exp (((w * t : Real) : Complex) * Complex.I)

theorem unit (w t : Real) : Complex.normSq (wave w t) = 1 := by
  unfold wave
  rw [<- Complex.sq_norm, Complex.norm_exp]
  simp

theorem add (w s t : Real) : wave w (s+t) = wave w s * wave w t := by
  unfold wave
  rw [mul_add, Complex.ofReal_add,add_mul, Complex.exp_add]

theorem minus (w t : Real) : wave w (-t) = star (wave w t) := by
  unfold wave
  rw [Complex.star_def, <- Complex.exp_conj]
  simp

private theorem period {w x y : Real} (h : wave w x = wave w y) :
    exists k : Int, w * (x-y) = k * (2 * Real.pi) := by
  apply (Complex.exp_eq_exp_iff_exists_int.mp h).elim
  intro k hk
  have d := congrArg Complex.im hk
  simp at d
  exact Exists.intro k (by linarith only [d])

theorem unwrap {x y : Real} (h : wave 1 x = wave 1 y)
    (k : wave (Real.sqrt 2) x = wave (Real.sqrt 2) y) : x = y := by
  apply (period h).elim
  intro i hi
  apply (period k).elim
  intro j hj
  rw [one_mul] at hi
  rw [hi] at hj
  by_cases z : i = 0
  . simpa [z,sub_eq_zero] using hi
  rw [<- mul_assoc] at hj
  have pos : 0 < (2:Real)*Real.pi := by positivity
  have eq := le_antisymm (le_of_mul_le_mul_right hj.le pos) (le_of_mul_le_mul_right hj.ge pos)
  exfalso
  apply irrational_sqrt_two.ne_rat ((j : Rat) / i)
  push_cast
  exact (eq_div_iff (by exact_mod_cast z)).mpr eq

/-- Exponentiation sends additive clock shifts to pointwise phase
changes. This link table is not assumed to be a Gram matrix. -/
def link (T : V -> V -> Real) (w : Real) (x y : V) : Complex :=
  wave w (offset T x y)

theorem transport (h : Timing.Gauge T U) (w : Real) :
    Phase.Gauge (link T w) (link U w) := by
  apply h.elim
  intro b hb
  refine Exists.intro (fun x => wave w (b x)) (And.intro (fun x => unit _ _) ?_)
  intro x y
  have shift : offset U x y = -b x + offset T x y + b y := by
    unfold offset
    rw [hb x y,hb y x]
    ring
  unfold link
  rw [shift,add,add,minus]

def circulation (T : V -> V -> Real) (o x y : V) : Real :=
  offset T o x + offset T x y + offset T y o

def record (w t : Real) := Phase.gram (Phase.states (wave w t))

theorem fixed_probabilities (w t : Real) (i j : Fin 3) :
    Complex.normSq (record w t i j) = if i = j then 1 else 1/4 :=
  Phase.states_probability (unit w t) i j

theorem link_product (w : Real) (o x y : V) :
    link T w o x * link T w x y * link T w y o = wave w (circulation T o x y) := by
  unfold link circulation
  rw [add,add]

/-- No phase convention for the three states can change this product. -/
theorem readout {w x y : Real} :
    Phase.Gauge (record w x) (record w y) <-> wave w x = wave w y := by
  constructor
  . intro h
    have eq := Phase.triangle_eq h 0 1 2
    unfold record at eq
    rw [Phase.states_triangle,Phase.states_triangle] at eq
    exact (div_left_inj' (by norm_num : Ne (8 : Complex) 0)).mp eq
  intro h
  unfold record
  rw [h]
  exact Exists.intro (fun _ => 1) (And.intro (by simp) (by simp))

theorem phase_alias :
    Phase.Gauge (record 1 0) (record 1 (2*Real.pi)) /\
    Not (Phase.Gauge (record (Real.sqrt 2) 0) (record (Real.sqrt 2) (2*Real.pi))) := by
  have h : wave 1 0 = wave 1 (2*Real.pi) := by
    simp [wave,Complex.exp_two_pi_mul_I]
  exact And.intro (readout.mpr h) (fun k =>
    (ne_of_lt (by positivity : (0:Real) < 2*Real.pi)) (unwrap h (readout.mp k)))

def SameReadouts (o : V) (T U : V -> V -> Real) (w : Real) : Prop :=
  forall x y, Ne o x -> Ne x y -> Ne y o ->
    Phase.Gauge (record w (circulation T o x y)) (record w (circulation U o x y))

/-- Each anchored triangle gets a separate experiment at each frequency.
Reciprocal sums are supplied independently. No bound on times is used. -/
theorem clock_iff_quantum (o : V) :
    Timing.Gauge T U <->
    (forall x y, radar T x y = radar U x y) /\
    SameReadouts o T U 1 /\ SameReadouts o T U (Real.sqrt 2) := by
  constructor
  . intro h
    have read (w : Real) : SameReadouts o T U w := by
      intro x y _ _ _
      apply readout.mpr
      rw [<- link_product, <- link_product]
      exact Phase.triangle_eq (transport h w) o x y
    refine And.intro ?_ (And.intro (read _) (read _))
    intro x y
    unfold radar
    rw [((Timing.gauge_iff o).mp h).1 x y]
  . intro h
    have sums (x y : V) : T x y + T y x = U x y + U y x := by
      have he := h.1 x y
      unfold radar at he
      linarith only [he]
    apply (Timing.gauge_iff o).mpr
    refine And.intro sums ?_
    intro x y ox xy yo
    have eq := unwrap (readout.mp (h.2.1 x y ox xy yo))
      (readout.mp (h.2.2 x y ox xy yo))
    unfold circulation offset at eq
    linarith only [eq,sums o x,sums x y,sums y o]

/-- Even an irrational second frequency cannot give a uniform
finite-precision inverse over unbounded times. The first reading
agrees exactly, the second can be arbitrarily close. -/
theorem unstable (w L : Real) {e : Real} (he : 0 < e) :
    exists x y : Real, 0 <= x /\ x < y /\ L < y-x /\
      wave 1 x = wave 1 y /\ dist (wave w x) (wave w y) < e := by
  let t (n : Nat) := (n:Real) * (2 * Real.pi)
  have fix (n) : wave 1 (t n) = 1 := by
    unfold wave t
    rw [one_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat,mul_assoc]
    simp
  let f (n : Nat) := wave w (t n)
  have ball (n) : Membership.mem (Metric.closedBall (0 : Complex) 1) (f n) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    simp [f,wave,Complex.norm_exp]
  apply ((isCompact_closedBall (0 : Complex) 1).tendsto_subseq ball).elim
  intro z hz
  apply hz.2.elim
  intro p hp
  apply (Metric.cauchySeq_iff.mp hp.2.cauchySeq e he).elim
  intro n hn
  have pos : 0 < 2*Real.pi := by positivity
  let b := t (p n) + max L 0
  apply (exists_nat_gt (b / (2*Real.pi))).elim
  intro k hk
  have inc : (k : Real) <= (p (n + k) : Real) := by
    exact_mod_cast (Nat.le_add_left k n).trans (hp.1.id_le (n+k))
  have lt : b < t (p (n+k)) := by
    have eq : b = b / (2*Real.pi) * (2*Real.pi) := (div_eq_iff pos.ne').mp rfl
    exact eq.trans_lt (mul_lt_mul_of_pos_right (hk.trans_le inc) pos)
  unfold b at lt
  refine Exists.intro (t (p n)) (Exists.intro (t (p (n+k)))
    (And.intro (mul_nonneg (Nat.cast_nonneg _) pos.le) (And.intro ?_
      (And.intro ?_ (And.intro ?_ (hn n le_rfl (n+k) (Nat.le_add_right n k)))))))
  . linarith only [lt,le_max_right L 0]
  . linarith only [lt,le_max_left L 0]
  . rw [fix,fix]


end Observer.Bridge
