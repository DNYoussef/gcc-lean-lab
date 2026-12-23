import CausalCost

/-! Complete ordered-pair observations. A timestamp is the receiving
clock at first arrival minus the sending clock at emission. Clock rates
agree but origins can differ, so a timestamp may be negative. -/
set_option autoImplicit false
noncomputable section
namespace Observer.MetricRecovery
open Observer.CausalCost

variable {V : Type} {T C : V -> V -> Real}

def radar (T : V -> V -> Real) (x y : V) := (T x y + T y x) / 2
def offset (T : V -> V -> Real) (o x : V) := (T o x - T x o) / 2

/-- All tests are on observations. It suffices to compare circulation
in the two directions on triangles through a single reference site. -/
structure Checks (T C : V -> V -> Real) (o : V) : Prop where
  loop : forall x, T x x = 0
  triangle : forall x y z, T x z <= T x y + T y z
  cycle : forall x y, T o x + T x y + T y o = T o y + T y x + T x o
  tariff : Exists fun r : Real => 0 < r /\ forall x y, C x y = r * radar T x y

/-- Reciprocal propagation at speed s and price p per bit per distance. -/
structure Fits (T C : V -> V -> Real) (D : PseudoMetricSpace V)
    (s p : Real) (b : V -> Real) : Prop where
  speed : 0 < s
  price : 0 < p
  time : forall x y, T x y = D.dist x y / s + b y - b x
  bill : forall x y, C x y = p * D.dist x y

variable {o : V} {D : PseudoMetricSpace V} {s p : Real} {b : V -> Real}

theorem recover (h : Fits T C D s p b) (x y : V) :
    D.dist x y = s * radar T x y /\ b y - b x = offset T x y := by
  unfold radar offset
  rw [h.time, h.time y x, D.dist_comm y x]
  have hs := h.speed
  constructor <;> field_simp <;> ring

theorem necessary (h : Fits T C D s p b) (a : V) : Checks T C a := by
  constructor
  . intro x
    rw [h.time, D.dist_self, zero_div, zero_add, sub_self]
  . intro x y z
    rw [h.time, h.time x y, h.time y z]
    have k := div_le_div_of_nonneg_right (D.dist_triangle x y z) h.speed.le
    rw [add_div] at k
    linarith
  . intro x y
    have ax := (recover h a x).2
    have xy := (recover h x y).2
    have ay := (recover h a y).2
    unfold offset at ax xy ay
    linarith
  . refine Exists.intro (p*s) (And.intro (mul_pos h.price h.speed) ?_)
    intro x y
    rw [h.bill, (recover h x y).1, mul_assoc]

/-- Length units are free. The construction permits distinct sites
at zero separation, so a pseudometric is the strongest general claim. -/
def geometry (h : Checks T C o) (hs : 0 < s) : PseudoMetricSpace V where
  dist x y := s * radar T x y
  dist_self x := by simp [radar, h.loop]
  dist_comm x y := by rw [radar, radar, add_comm (T x y)]
  dist_triangle x y z := by
    rw [<- mul_add]
    apply mul_le_mul_of_nonneg_left _ hs.le
    unfold radar
    linarith [h.triangle x y z, h.triangle z y x]

/-- The same observations admit every positive speed, with a
compensating uniform price and the same inferred clock differences. -/
theorem realize (h : Checks T C o) (hs : 0 < s) :
    Exists fun q => Fits T C (geometry h hs) s q (offset T o) := by
  cases h.tariff
  rename_i r pair
  have hr := pair.1
  have bill := pair.2
  refine Exists.intro (r/s) (Fits.mk hs (div_pos hr hs) ?_ ?_)
  . intro x y
    change T x y = s * radar T x y / s + offset T o y - offset T o x
    rw [show s * radar T x y / s = radar T x y by field_simp]
    unfold radar offset
    linarith [h.cycle x y]
  . intro x y
    change C x y = r/s * (s * radar T x y)
    rw [bill]
    field_simp

theorem checks_iff (a : V) :
    Checks T C a <-> Exists fun M => Exists fun v => Exists fun q =>
      Exists fun f => Fits T C M v q f := by
  constructor
  . intro h
    have hs : (0 : Real) < 1 := zero_lt_one
    cases realize h hs
    rename_i q fit
    exact Exists.intro _ (Exists.intro _ (Exists.intro q (Exists.intro _ fit)))
  . exact fun e => e.elim fun _ u => u.elim fun _ v =>
      v.elim fun _ w => w.elim fun _ fit => necessary fit a

/-- A single known positive baseline fixes both conversion factors,
every distance, and all clock differences. -/
theorem calibrated (h : Fits T C D s p b) (x y : V) (L : Real)
    (pos : 0 < L) (base : D.dist x y = L) :
    s = L / radar T x y /\ p = C x y / L /\
      forall i j, D.dist i j = L / radar T x y * radar T i j /\
        b j - b i = offset T i j := by
  have k := (recover h x y).1
  rw [base] at k
  have nz : Ne (radar T x y) 0 := by
    intro z
    rw [z, mul_zero] at k
    exact pos.ne' k
  have speed := (eq_div_iff nz).mpr k.symm
  refine And.intro speed (And.intro ((eq_div_iff pos.ne').mpr ?_) ?_)
  . rw [h.bill, base]
  . intro i j
    rw [<- speed]
    exact recover h i j

/-- Exact feasible distances for a single noisy pair with calibrated
units. Forward and reverse timestamps have separate tolerances. The
clock difference is unknown. Other sites may add constraints. -/
theorem noisy_pair (f r c ef er ec d : Real) (hf : 0 <= ef) (hr : 0 <= er) :
    (0 <= d /\ |d - c| <= ec /\ Exists fun delta : Real =>
      |d + delta - f| <= ef /\ |d - delta - r| <= er) <->
    max 0 (max (c - ec) ((f + r - ef - er)/2)) <= d /\
      d <= min (c + ec) ((f + r + ef + er)/2) := by
  simp only [max_le_iff, le_min_iff, abs_le]
  constructor
  . intro h
    cases h.2.2
    rename_i delta k
    exact And.intro (And.intro h.1 (And.intro (by linarith [h.2.1]) (by linarith)))
      (And.intro (by linarith [h.2.1]) (by linarith))
  . intro h
    refine And.intro h.1.1 (And.intro (And.intro (by linarith) (by linarith)) ?_)
    refine Exists.intro (max (f - d - ef) (d - r - er)) ?_
    have lo := le_max_left (f - d - ef) (d - r - er)
    have hi := le_max_right (f - d - ef) (d - r - er)
    have a : max (f - d - ef) (d - r - er) <= f - d + ef :=
      max_le (by linarith) (by linarith)
    have z : max (f - d - ef) (d - r - er) <= d - r + er :=
      max_le (by linarith) (by linarith)
    constructor <;> constructor <;> linarith

/-- In travel-time units, can a local schedule deliver a bit under
both a timestamp limit and a bill limit? Clocks only affect the stamp. -/
def Deliver [PseudoMetricSpace V] (x y : V) (delta price stamp budget : Real) : Prop :=
  Exists fun m => Exists fun P : Plan V 1 m => Exists fun start => Exists fun finish =>
    P.src = x /\ Timed P start finish /\ Reads P y /\ price * cost P dist <= budget /\
    Exists fun i => P.rx i = y /\ finish i <= stamp - delta /\
      Ne (P.bit (fun _ => false) i) (P.bit (fun _ => true) i)

/-- The unit-speed model realizes the full joint acceptance
region, including its boundary, when direct links are available. -/
theorem frontier [PseudoMetricSpace V] (x y : V) (delta price stamp budget : Real)
    (hp : 0 < price) :
    Deliver x y delta price stamp budget <->
      dist x y + delta <= stamp /\ price * dist x y <= budget := by
  constructor
  . intro e
    cases e
    rename_i m e
    cases e
    rename_i P e
    cases e
    rename_i start e
    cases e
    rename_i finish h
    rw [<- h.1]
    have t := deadline P h.2.1 y (stamp - delta) (a := fun _ => false)
      (b := fun _ => true) h.2.2.2.2
    have k := distance_floor P (timed_local P h.2.1) h.2.2.1
    simp only [Nat.cast_one, mul_one] at k
    exact And.intro (by linarith) ((mul_le_mul_of_nonneg_left k hp.le).trans h.2.2.2.1)
  . intro h
    refine Exists.intro 1 (Exists.intro (direct x y 1)
      (Exists.intro (fun _ => 0) (Exists.intro (fun _ => dist x y) ?_)))
    refine And.intro rfl (And.intro ?_ (And.intro (distance_attained x y 1).2.1
      (And.intro ?_ ?_)))
    . exact Timed.mk (fun _ => le_rfl) (fun _ => by simp [direct])
        (fun _ _ _ ne => (ne rfl).elim)
    . rw [(distance_attained x y 1).2.2, Nat.cast_one, mul_one]
      exact h.2
    . exact Exists.intro 0 (And.intro rfl (And.intro (by linarith) (by simp [direct])))


/-- Under the observational tests, reconstruct a network in time units.
All ordered pairs reproduce both measured thresholds simultaneously. -/
theorem operational (h : Checks T C o) :
    letI := geometry h (zero_lt_one : (0 : Real) < 1)
    Exists fun r : Real => 0 < r /\ forall x y t c,
      Deliver x y (offset T o y - offset T o x) r t c <-> T x y <= t /\ C x y <= c := by
  letI := geometry h (zero_lt_one : (0 : Real) < 1)
  cases realize h (zero_lt_one : (0 : Real) < 1)
  rename_i r fit
  refine Exists.intro r (And.intro fit.price ?_)
  intro x y t c
  rw [frontier _ _ _ _ _ _ fit.price, fit.time, fit.bill, div_one, <- add_sub_assoc]


end Observer.MetricRecovery
