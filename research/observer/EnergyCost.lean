import CausalCost
import ModularGap
import Discovery.Resistance

/-! Two separate accounts for one exact reader. The pulse estimate is
per run, the reset estimate is for mean heat to an initially thermal bath.
No addition of the bounds or universal cost of a transmitted bit.

Electrical normalization: Doyle and Snell, arXiv:math/0001057, Ex. 1.3.11.
Entropy balance with memory: Reeb and Wolf, arXiv:1306.4352, Eqs. 18, 59.
Here all laws are finite and classical. Physical hypotheses are inputs. -/
set_option autoImplicit false
noncomputable section
namespace Observer.EnergyCost
open CausalCost Fuller.Belief Translation ModularGap

variable {V E : Type} [Fintype E] {n m : Nat} (P : Plan V n m) (v : V)

section Electrical
open Discovery.Entropy

/-- Each listed edge is counted once. Potentials in volts and conductances
in siemens give power in watts. The slots are disjoint rectangular pulses
of duration t for input x. Only external arrivals at v need a signed
voltage margin d (positive for true, negative for false) and a linked terminal pair with resistance at most r.
The resistance here is the library's variational constant. -/
theorem pulse_floor (h : Local P) (hv : Reads P v) (away : Ne v P.src)
    {a b : E -> V} {w : E -> Real} (hw : forall e, 0 <= w e)
    (x : Packet n) (volts : Fin m -> V -> Real) {t d r : Real}
    (ht : 0 < t) (hd : 0 < d) (hr : 0 < r)
    (pulse : forall i, P.rx i = v -> Ne (P.tx i) v ->
      Linked a b w (P.tx i) v /\ resistance a b w (P.tx i) v <= r /\
      d <= if P.bit x i then volts i (P.tx i) - volts i v else volts i v - volts i (P.tx i)) :
    n * (t * d^2) <= r * (Finset.univ.sum fun i =>
      t * Discovery.Entropy.energy a b w (volts i)) := by
  classical
  let C (i : Fin m) := P.rx i = v /\ Ne (P.tx i) v
  have count := CausalCost.cut P h (fun x => x = v) (Ne.symm away) rfl hv C
    (fun _ out hit => And.intro hit out)
  apply (mul_le_mul_of_nonneg_right count (mul_nonneg ht.le (sq_nonneg d))).trans
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : C i
  . rw [if_pos hi, one_mul, mul_left_comm r]
    have facts := pulse i hi.1 hi.2
    have ctrl := ((resistance_spec hw facts.1 hi.2).2 r).mpr facts.2.1
    have gap : d <= |volts i (P.tx i) - volts i v| := by
      apply facts.2.2.trans
      split
      . exact le_abs_self _
      rw [abs_sub_comm]
      exact le_abs_self _
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq.mpr ((abs_of_nonneg hd.le).le.trans gap)).trans (ctrl (volts i))) ht.le
  rw [if_neg hi, zero_mul]
  exact mul_nonneg hr.le (mul_nonneg ht.le (energy_nonneg a b hw _))

/-- With an ideal sign detector and no fixed noise margin, a single
unit-conductance edge held for one second carries either bit at arbitrarily
small dissipation. This does not model thermal noise or detector cost. -/
theorem small_signal {budget : Real} (pos : 0 < budget) :
    Exists fun signal : Bool -> Bool -> Real => forall bit,
      (0 < signal bit true - signal bit false <-> bit = true) /\
      Discovery.Entropy.energy (fun _ : Unit => true) (fun _ => false)
        (fun _ => 1) (signal bit) < budget := by
  let d := Real.sqrt (budget / 2)
  have hd : 0 < d := Real.sqrt_pos_of_pos (half_pos pos)
  have low : d^2 < budget := (Real.sq_sqrt (half_pos pos).le).trans_lt (half_lt_self pos)
  refine Exists.intro (fun bit terminal => if terminal then (if bit then d else -d) else 0) ?_
  intro bit
  cases bit <;> simp [Discovery.Entropy.energy, hd, low, hd.le]

end Electrical

variable {X Y B : Type} [Fintype X] [Fintype Y] [Fintype B]

/-- Distribution of a deterministic record. -/
def record (p : Law X) (f : X -> Y) : Law Y := by
  classical
  exact {
    mass := fun y => (Finset.univ.filter fun x => f x = y).sum p.mass
    pos := fun _ => Finset.sum_nonneg fun x _ => p.pos x
    total := (Finset.sum_fiberwise Finset.univ f p.mass).trans p.total }

/-- Evaluate the log on the realized record, including zero-mass atoms. -/
private theorem entropy_record (p : Law X) (f : X -> Y) :
    entropy (record p f) = Finset.univ.sum fun x =>
      -p.mass x * Real.log ((record p f).mass (f x)) := by
  classical
  rw [<- Finset.sum_fiberwise Finset.univ f, entropy]
  apply Finset.sum_congr rfl
  intro y _
  unfold Bridge.Entropy.eta
  rw [show (record p f).mass y =
    (Finset.univ.filter fun x => f x = y).sum p.mass from rfl,
    <- Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]
  rfl

theorem entropy_exact (p : Law X) {f : X -> Y} (hf : Function.Injective f) :
    entropy (record p f) = entropy p := by
  classical
  have same (x : X) : (record p f).mass (f x) = p.mass x := by
    change (Finset.univ.filter fun i => f i = f x).sum p.mass = _
    apply Finset.sum_eq_single x
    . intro i hi ne
      exact (ne (hf (Finset.mem_filter.mp hi).2)).elim
    simp
  rw [entropy_record]
  simp only [same, entropy, Bridge.Entropy.eta]

theorem entropy_le (p : Law X) (f : X -> Y) : entropy (record p f) <= entropy p := by
  classical
  rw [entropy_record, entropy]
  apply Finset.sum_le_sum
  intro x _
  have h : p.mass x <= (record p f).mass (f x) :=
    Finset.single_le_sum (f := p.mass) (fun i _ => p.pos i)
      (Finset.mem_filter.mpr (And.intro (Finset.mem_univ x) rfl))
  rcases (p.pos x).eq_or_lt with z|pos
  . simp [Bridge.Entropy.eta, <- z]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log pos h) (neg_nonpos.mpr pos.le)

theorem entropy_constant (p : Law X) (y : Y) :
    entropy (record p (fun _ => y)) = 0 := by
  classical
  have unit : (record p (fun _ => y)).mass y = 1 := by simp [record, p.total]
  simp [entropy_record, unit]

/-- Mean reservoir energy at fixed level energies U. -/
def bathEnergy (U : B -> Real) (q : Law B) := Finset.univ.sum fun b => q.mass b * U b

/-- At positive thermal energy kT, the initial Gibbs law q has full
support and U = c - kT log q. The heat deposited in this bath dominates
kT times its entropy increase. This follows from relative entropy. -/
theorem bath_floor (U : B -> Real) (q q' : Law B) {kT c : Real}
    (temp : 0 < kT) (full : forall b, 0 < q.mass b)
    (gibbs : forall b, U b = c - kT * Real.log (q.mass b)) :
    kT * (entropy q' - entropy q) <= bathEnergy U q' - bathEnergy U q := by
  have mean_eq (r : Law B) : bathEnergy U r = c + kT * energy r q := by
    have step (b : B) : r.mass b * U b =
        r.mass b * c + kT * (-r.mass b * Real.log (q.mass b)) := by
      rw [gibbs]
      ring
    simp only [bathEnergy, step, Finset.sum_add_distrib, <- Finset.sum_mul,
      <- Finset.mul_sum, r.total, one_mul, energy]
  rw [mean_eq, mean_eq, add_sub_add_left_eq_sub, <- mul_sub]
  exact mul_le_mul_of_nonneg_left (bound q' q (fun b _ => full b)) temp.le

/-- Incoming transcript, with unused positions set to false. -/
def inbox [DecidableEq V] (x : Packet n) : Packet m :=
  fun i => if P.rx i = v then P.bit x i else false

/-- The reader resets its inbox in the presence of side information.
The entropy balance assumes no unaccounted entropy sink. Only a bound on
final joint entropy is needed. A blank inbox and unchanged side record
suffice with zero residual. This is a necessary bound, not a feasibility
claim for exact finite-bath erasure. In particular a retained full copy makes the ideal floor zero. -/
theorem reset_floor [DecidableEq V] (hv : Reads P v) (away : Ne v P.src)
    (p : Law (Packet n)) (side : Packet n -> Y)
    (U : B -> Real) (q q' : Law B) {kT c residual : Real}
    (temp : 0 < kT) (full : forall b, 0 < q.mass b)
    (gibbs : forall b, U b = c - kT * Real.log (q.mass b))
    (final : Law (Prod (Packet m) Y))
    (reset : entropy final <= entropy (record p side) + residual)
    (balance : entropy (record p (fun x => (inbox P v x, side x))) + entropy q <=
      entropy final + entropy q') :
    kT * (entropy p - entropy (record p side) - residual) <=
      bathEnergy U q' - bathEnergy U q := by
  have inj : Function.Injective (fun x => (inbox P v x, side x)) := by
    intro x y eq
    apply hv.resolve_left away x y
    intro i hit
    have agree : inbox P v x i = inbox P v y i := congrFun (congrArg Prod.fst eq) i
    simpa only [inbox, hit, if_true] using agree
  rw [entropy_exact p inj] at balance
  apply le_trans _ (bath_floor U q q' temp full gibbs)
  exact mul_le_mul_of_nonneg_left (by linarith only [balance, reset]) temp.le

/-- For an equiprobable packet the initial entropy in nats is n log 2.
No fairness assumption is needed by either floor above. -/
theorem uniform_packet (p : Law (Packet n))
    (fair : forall x, p.mass x = 1 / (2 : Real)^n) :
    entropy p = n * Real.log 2 := by
  have step (x : Packet n) : Bridge.Entropy.eta (p.mass x) =
      p.mass x * (n * Real.log 2) := by
    rw [Bridge.Entropy.eta, fair, one_div, Real.log_inv, Real.log_pow, neg_mul_neg]
  simp only [entropy, step, <- Finset.sum_mul, p.total, one_mul]

end Observer.EnergyCost
