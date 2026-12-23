import GlobalRecovery
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Single-source, fixed schedule, point-to-point bit transmissions. -/
set_option autoImplicit false
noncomputable section
namespace Observer.CausalCost
open Fuller.Belief MeasureTheory

variable {V : Type} {n m : Nat}

/-- Fix one shared preliminary record. The input labels 2^n distinct
answers still possible. Transmitter, receiver and timing are public
and input-independent. Each event delivers exactly one noiseless bit. -/
structure Plan (V : Type) (n m : Nat) where
  src : V
  tx : Fin m -> V
  rx : Fin m -> V
  bit : Packet n -> Fin m -> Bool

variable (P : Plan V n m)

/-- Only the source can depend directly on the answer. -/
def Local : Prop :=
  forall i a b, Ne (P.tx i) P.src ->
    (forall j, j < i -> P.rx j = P.tx i -> P.bit a j = P.bit b j) ->
    P.bit a i = P.bit b i

def Reads (v : V) : Prop :=
  v = P.src \/ forall a b, (forall i, P.rx i = v -> P.bit a i = P.bit b i) -> a = b

def cost (d : V -> V -> Real) := Finset.univ.sum fun i => d (P.tx i) (P.rx i)

private theorem capacity (C : Fin m -> Prop) [DecidablePred C]
    (decode : forall a b, (forall i, C i -> P.bit a i = P.bit b i) -> a = b) :
    (n : Real) <= Finset.univ.sum (fun i => if C i then (1 : Real) else 0) := by
  let recorded := Finset.univ.filter C
  let code := fun a (i : recorded) => P.bit a i.val
  have inj : Function.Injective code := by
    intro a b eq
    exact decode a b (fun i hi => congrFun eq (Subtype.mk i
      (Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hi))))
  have size := Fintype.card_le_of_injective code inj
  simp only [Packet,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe] at size
  rw [Finset.sum_boole]
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

/-- A transcript covering all entries to a source-free region determines
every bit received there. Feedback may leave and re-enter the region. -/
theorem cut (h : Local P) (S : V -> Prop) (out : Not (S P.src))
    {v : V} (inside : S v) (hv : Reads P v)
    (C : Fin m -> Prop) [DecidablePred C]
    (covers : forall i, Not (S (P.tx i)) -> S (P.rx i) -> C i) :
    (n : Real) <= Finset.univ.sum (fun i => if C i then (1 : Real) else 0) := by
  apply capacity P C
  intro a b eq
  have agree (i : Fin m) (hi : S (P.rx i)) : P.bit a i = P.bit b i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases t : S (P.tx i)
      . apply h i a b (fun e => out (e.subst (motive := S) t))
        intro j small e
        exact ih j small (e.symm.subst (motive := S) t)
      . exact eq i (covers i t hi)
  have read := hv.resolve_left (fun e => out (e.subst (motive := S) inside))
  exact read a b (fun i e => agree i (e.symm.subst (motive := S) inside))

private def band (a b c : Real) := (Set.Ioc a b).indicator (fun _ => c)

private theorem finite_band (a b c : Real) : Integrable (band a b c) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

private theorem area (a b c : Real) (h : a <= b) :
    integral volume (band a b c) = (b-a)*c := by
  unfold band
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr h), smul_eq_mul]

/-- Every collection of scheduled uses covering the boundary between
two readers has at least n bits. Only endpoints enter this predicate. -/
def CutBound (u v : V) : Prop :=
  forall (S : V -> Prop), S u -> Not (S v) ->
    forall (C : Fin m -> Prop) [DecidablePred C],
      (forall i, S (P.tx i) -> Not (S (P.rx i)) -> C i) ->
      (forall i, Not (S (P.tx i)) -> S (P.rx i) -> C i) ->
      (n : Real) <= Finset.univ.sum (fun i => if C i then (1 : Real) else 0)

theorem classical_bound (h : Local P) {u v : V} (hu : Reads P u) (hv : Reads P v) :
    CutBound P u v := by
  intro S su sv C _ forward back
  by_cases src : S P.src
  . apply cut P h (fun x => Not (S x)) (not_not.mpr src) sv hv C
    exact fun i x y => forward i (not_not.mp x) y
  exact cut P h S src su hu C back

/-- Integrate a cut inequality over all thresholds of a scalar projection. -/
theorem projection_of_cut (p : V -> Real) {u v : V}
    (bound : CutBound P u v) (order : p u <= p v) :
    (p v - p u)*n <= cost P (fun a b => |p a - p b|) := by
  let lo i := min (p (P.tx i)) (p (P.rx i))
  let hi i := max (p (P.tx i)) (p (P.rx i))
  let f i := band (lo i) (hi i) 1
  have step (t : Real) : band (p u) (p v) n t <= Finset.univ.sum (fun i => f i t) := by
    by_cases mem : Membership.mem (Set.Ioc (p u) (p v)) t
    . rw [band, Set.indicator_of_mem mem]
      let C := fun i => Membership.mem (Set.Ioc (lo i) (hi i)) t
      have eq (i) : f i t = if C i then 1 else 0 := by
        simp only [f, band, C, Set.indicator_apply]
      simp_rw [eq]
      apply bound (fun x => p x < t) mem.1 (not_lt.mpr mem.2) C
      . intro i x y
        exact And.intro (min_lt_of_left_lt x) (le_max_of_le_right (le_of_not_gt y))
      . intro i x y
        exact And.intro (min_lt_of_right_lt y) (le_max_of_le_left (le_of_not_gt x))
    . rw [band, Set.indicator_of_notMem mem]
      exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hf : forall i, Membership.mem Finset.univ i -> Integrable (f i) volume :=
    fun i _ => finite_band _ _ _
  have k := integral_mono (finite_band (p u) (p v) n) (integrable_finset_sum _ hf) step
  rw [area _ _ _ order, integral_finset_sum _ hf] at k
  refine k.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  rw [show f i = band (lo i) (hi i) 1 by rfl, area _ _ _ (min_le_max), mul_one]
  dsimp only
  rcases le_total (p (P.tx i)) (p (P.rx i)) with l|r
  . rw [max_eq_right l, min_eq_left l, abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  . rw [max_eq_left r, min_eq_right r, abs_of_nonneg (sub_nonneg.mpr r)]

/-- Integrate the transcript bound over all cuts of a scalar projection.
Neither the source nor the other relays must lie between the two readers. -/
theorem projection (h : Local P) (p : V -> Real) {u v : V}
    (hu : Reads P u) (hv : Reads P v) (order : p u <= p v) :
    (p v - p u)*n <= cost P (fun a b => |p a - p b|) := by
  exact projection_of_cut P p (classical_bound P h hu hv) order

/-- In a metric space, any scheme reaching a target costs at least
the direct distance per bit. -/
theorem distance_floor [PseudoMetricSpace V] (h : Local P) {v : V} (hv : Reads P v) :
    dist P.src v * n <= cost P dist := by
  have k := projection P h (fun x => dist x P.src) (u := P.src) (Or.inl rfl) hv
    (by simp)
  simp only [dist_self, sub_zero] at k
  rw [dist_comm P.src v]
  exact k.trans (Finset.sum_le_sum fun i _ => abs_dist_sub_le _ _ _)

def direct (a b : V) (k : Nat) : Plan V k k :=
  Plan.mk a (fun _ => a) (fun _ => b) (fun bits i => bits i)

/-- Direct communication attains the lower bound, including zero bits. -/
theorem distance_attained [PseudoMetricSpace V] (a b : V) (k : Nat) :
    Local (direct a b k) /\ Reads (direct a b k) b /\
    cost (direct a b k) dist = dist a b * k := by
  refine And.intro (fun _ _ _ ne => (ne rfl).elim)
    (And.intro (Or.inr (fun _ _ eq => funext (fun i => eq i rfl))) ?_)
  simp [cost, direct, mul_comm]

/-- Pair two projections. Their combined variation bounds the cost
when each displacement dominates both coordinates. -/
theorem diagonals (h : Local P) (x y : V -> Real) (d : V -> V -> Real)
    (dx : forall a b, |x a - x b| <= d a b)
    (dy : forall a b, |y a - y b| <= d a b)
    {a b c e : V} (ha : Reads P a) (hb : Reads P b) (hc : Reads P c) (he : Reads P e)
    (s : x a + y a <= x b + y b) (t : x c - y c <= x e - y e) :
    ((x b + y b - (x a + y a)) + (x e - y e - (x c - y c)))/2 * n <= cost P d := by
  have left := projection P h (fun i => x i + y i) ha hb s
  have right := projection P h (fun i => x i - y i) hc he t
  have edge (i : Fin m) :
      |x (P.tx i) + y (P.tx i) - (x (P.rx i) + y (P.rx i))| +
      |x (P.tx i) - y (P.tx i) - (x (P.rx i) - y (P.rx i))| <=
      2 * d (P.tx i) (P.rx i) := by
    have X := abs_le.mp (dx (P.tx i) (P.rx i))
    have Y := abs_le.mp (dy (P.tx i) (P.rx i))
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have both := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge i)
  rw [Finset.sum_add_distrib, <- Finset.mul_sum] at both
  unfold cost at *
  linarith only [left, right, both]

/-- All four corners read, arbitrary other sites are allowed. Each link
must cost at least its horizontal and its vertical displacement. -/
theorem rectangle (h : Local P) (x y : V -> Real) (d : V -> V -> Real)
    (dx : forall a b, |x a - x b| <= d a b)
    (dy : forall a b, |y a - y b| <= d a b)
    {a b c e : V} (ha : Reads P a) (hb : Reads P b) (hc : Reads P c) (he : Reads P e)
    (left : x a = x c) (right : x b = x e)
    (bottom : y a = y e) (top : y b = y c)
    (width : x a <= x b) (height : y a <= y b) :
    ((x b - x a) + (y b - y a))*n <= cost P d := by
  have k := diagonals P h x y d dx dy ha hb hc he (by linarith) (by linarith)
  rw [<- left, <- right, <- bottom, <- top] at k
  linarith only [k]

section Corners
variable (Q : Plan (Fin 4) n m)

/-- Corners 0,1 on the left and 2,3 on the right, source at 0.
Charge one short side for each new reader and the excess width
for the first crossing of the gap, per bit. -/
theorem four_sites (h : Local Q) (src : Q.src = 0) (read : forall v, Reads Q v)
    (d : Fin 4 -> Fin 4 -> Real) (w z : Real) (short : 0 <= z) (wide : z <= w)
    (base : forall a b, (if a = b then 0 else z) <= d a b)
    (gap : forall a b, a < 2 -> 2 <= b -> w <= d a b) :
    (w+2*z)*n <= cost Q d := by
  let hit (j : Fin 4) (i : Fin m) := Ne (Q.tx i) j /\ Q.rx i = j
  let across (i : Fin m) := Q.tx i < 2 /\ 2 <= Q.rx i
  have single (j : Fin 4) (ne : Ne j 0) :=
    cut Q h (fun a => a = j) (by rw [src]; exact Ne.symm ne) rfl (read j) (hit j)
      (fun _ a b => And.intro a b)
  have cross := cut Q h (fun a => 2 <= a) (by rw [src]; decide)
    (v := 2) le_rfl (read 2) across (fun _ a b => And.intro (lt_of_not_ge a) b)
  have step (i : Fin m) :
      z*((if hit 1 i then (1 : Real) else 0) + (if hit 2 i then 1 else 0) +
        (if hit 3 i then 1 else 0)) +
      (w-z)*(if across i then 1 else 0) <= d (Q.tx i) (Q.rx i) := by
    have b := base (Q.tx i) (Q.rx i)
    have g := gap (Q.tx i) (Q.rx i)
    unfold hit across
    generalize Q.tx i = u at *
    generalize Q.rx i = v at *
    fin_cases u <;> fin_cases v <;> simp +decide at b g <;> simp +decide <;> linarith
  have all := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  simp only [Finset.sum_add_distrib, <- Finset.mul_sum] at all
  unfold cost
  linarith only [all, mul_le_mul_of_nonneg_left (single 1 (by decide)) short,
    mul_le_mul_of_nonneg_left (single 2 (by decide)) short,
    mul_le_mul_of_nonneg_left (single 3 (by decide)) short,
    mul_le_mul_of_nonneg_left cross (sub_nonneg.mpr wide)]

/-- Source 0 sends the full packet to 1 and 2. Site 2 forwards to 3. -/
def tree (k : Nat) : Plan (Fin 4) k (k+k+k) where
  src := 0
  tx := Fin.append (fun _ : Fin (k+k) => 0) (fun _ : Fin k => 2)
  rx := Fin.append (Fin.append (fun _ : Fin k => 1) (fun _ : Fin k => 2))
    (fun _ : Fin k => 3)
  bit a := Fin.append (Fin.append a a) a

theorem attained (k : Nat) (d : Fin 4 -> Fin 4 -> Real) (w z : Real)
    (left : d 0 1 = z) (bottom : d 0 2 = w) (right : d 2 3 = z) :
    Local (tree k) /\ (forall v, Reads (tree k) v) /\
      cost (tree k) d = (w+2*z)*k := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro i
    refine Fin.addCases ?_ ?_ i
    . intro j a b ne
      simp [tree] at ne
    intro j a b _ past
    have lt : Fin.castAdd k (Fin.natAdd k j) < Fin.natAdd (k+k) j := by
      change (Fin.castAdd k (Fin.natAdd k j)).val < (Fin.natAdd (k+k) j).val
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      omega
    have eq := past _ lt (by simp only [tree, Fin.append_left, Fin.append_right])
    simpa only [tree, Fin.append_left, Fin.append_right] using eq
  . intro v
    fin_cases v
    . exact Or.inl rfl
    . right
      intro a b all
      funext j
      simpa only [tree, Fin.append_left, Fin.append_right] using
        all (Fin.castAdd k (Fin.castAdd k j)) (by
          simp only [tree, Fin.append_left]; rfl)
    . right
      intro a b all
      funext j
      simpa only [tree, Fin.append_left, Fin.append_right] using
        all (Fin.castAdd k (Fin.natAdd k j)) (by
          simp only [tree, Fin.append_left, Fin.append_right]; rfl)
    . right
      intro a b all
      funext j
      simpa only [tree, Fin.append_left, Fin.append_right] using
        all (Fin.natAdd (k+k) j) (by
          simp only [tree, Fin.append_right]; rfl)
  . unfold cost
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [tree, Fin.append_left, Fin.append_right, left, bottom, right]
    simp
    ring

end Corners

/-- Four terminals (0 to 3) and two additional relays (4 and 5).
One bit goes to the first relay, branches there, and branches again
when the second relay receives its copy. -/
def relay : Plan (Fin 6) 1 5 where
  src := 0
  tx := ![0,4,4,5,5]
  rx := ![4,1,5,2,3]
  bit a _ := a 0

theorem relay_valid : Local relay /\ forall v, Reads relay v := by
  constructor
  . intro i a b ne past
    fin_cases i
    . exact (ne rfl).elim
    . exact past 0 (by decide) rfl
    . exact past 0 (by decide) rfl
    . exact past 2 (by decide) rfl
    . exact past 2 (by decide) rfl
  have hit (v : Fin 6) (i : Fin 5) (dest : relay.rx i = v) : Reads relay v := by
    right
    intro a b eq
    funext j
    fin_cases j
    exact eq i dest
  intro v
  fin_cases v
  . exact Or.inl rfl
  . exact hit _ 1 rfl
  . exact hit _ 3 rfl
  . exact hit _ 4 rfl
  . exact hit _ 0 rfl
  . exact hit _ 2 rfl

def relayX : Fin 6 -> Real := ![0,0,10,10,Real.sqrt 3/6,10-Real.sqrt 3/6]
def relayY : Fin 6 -> Real := ![0,1,0,1,1/2,1/2]

def length (a b : Fin 6) :=
  Real.sqrt ((relayX a - relayX b)^2 + (relayY a - relayY b)^2)

/-- One Euclidean construction beats the four-site optimum. This
is an upper bound when arbitrary relay positions are allowed. -/
theorem relay_cost : cost relay length = 10 + Real.sqrt 3 /\ cost relay length < 12 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : Real) <= 3)
  have pos := Real.sqrt_nonneg 3
  have small : Real.sqrt 3 < 2 := by nlinarith
  have leg (a b : Fin 6)
      (x : (relayX a - relayX b)^2 = (Real.sqrt 3/6)^2)
      (y : (relayY a - relayY b)^2 = (1/2)^2) : length a b = Real.sqrt 3/3 := by
    unfold length
    rw [x,y,show (Real.sqrt 3/6)^2 + (1/2)^2 = (Real.sqrt 3/3)^2 by linarith]
    exact Real.sqrt_sq (by linarith)
  have bridge : length 4 5 = 10 - Real.sqrt 3/3 := by
    change Real.sqrt ((Real.sqrt 3/6 - (10-Real.sqrt 3/6))^2 +
      ((1:Real)/2 - 1/2)^2) = _
    rw [sub_self, zero_pow (by decide : Ne 2 0), add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
    ring
  have price : cost relay length = 10 + Real.sqrt 3 := by
    simp [cost,relay,Fin.sum_univ_succ]
    rw [bridge]
    have a := leg 0 4 (by change (0-Real.sqrt 3/6)^2 = _; ring)
      (by change ((0:Real)-1/2)^2 = _; ring)
    have b := leg 4 1 (by change (Real.sqrt 3/6-0)^2 = _; ring)
      (by change ((1:Real)/2-1)^2 = _; ring)
    have c := leg 5 2 (by change (10-Real.sqrt 3/6-10)^2 = _; ring)
      (by change ((1:Real)/2-0)^2 = _; ring)
    have e := leg 5 3 (by change (10-Real.sqrt 3/6-10)^2 = _; ring)
      (by change ((1:Real)/2-1)^2 = _; ring)
    linarith
  exact And.intro price (by linarith)

section Time
variable [PseudoMetricSpace V]

/-- Signal speed at most one. Local processors can only use earlier
events already delivered to the sender. Arbitrary parallelism is allowed. -/
structure Timed (start finish : Fin m -> Real) : Prop where
  epoch : forall i, 0 <= start i
  speed : forall i, start i + dist (P.tx i) (P.rx i) <= finish i
  past : forall i a b, Ne (P.tx i) P.src ->
    (forall j, j < i -> P.rx j = P.tx i -> finish j <= start i ->
      P.bit a j = P.bit b j) -> P.bit a i = P.bit b i

variable {start finish : Fin m -> Real}

theorem timed_local (h : Timed P start finish) : Local P :=
  fun i a b ne eq => h.past i a b ne (fun j l e _ => eq j l e)

/-- Even a single distinguishable pair must wait for a signal. -/
theorem deadline (h : Timed P start finish) (v : V) (t : Real)
    {a b : Packet n} (seen : Exists fun i =>
      P.rx i = v /\ finish i <= t /\ Ne (P.bit a i) (P.bit b i)) :
    dist P.src v <= t := by
  have earliest (i : Fin m) (early : finish i < dist P.src (P.rx i)) :
      P.bit a i = P.bit b i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have before : start i < dist P.src (P.tx i) := by
        linarith only [early, h.speed i, dist_triangle P.src (P.tx i) (P.rx i)]
      have ne : Ne (P.tx i) P.src := by
        intro eq
        rw [eq, dist_self] at before
        exact (h.epoch i).not_gt before
      apply h.past i a b ne
      intro j lt dest arrived
      apply ih j lt
      rw [dest]
      exact arrived.trans_lt before
  cases seen
  rename_i i hit
  rw [<- hit.1]
  exact (le_of_not_gt (fun e => hit.2.2 (earliest i e))).trans hit.2.1

/-- If the deadline rules out every intermediate site, all necessary
information must arrive directly. Repeated processing at v is free. -/
theorem urgent [DecidableEq V] (h : Timed P start finish)
    (v : V) (t : Real)
    (fast : forall u, Ne u P.src -> Ne u v -> t < dist P.src u + dist u v)
    (ready : forall a b, (forall i, P.rx i = v -> finish i <= t ->
      P.bit a i = P.bit b i) -> a = b) :
    (n : Real) <= Finset.univ.sum (fun i =>
      if P.tx i = P.src /\ P.rx i = v /\ finish i <= t then (1 : Real) else 0) := by
  apply capacity P (fun i => P.tx i = P.src /\ P.rx i = v /\ finish i <= t)
  intro a b eq
  apply ready a b
  intro i dest bytime
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases src : P.tx i = P.src
    . exact eq i (And.intro src (And.intro dest bytime))
    apply h.past i a b src
    intro j lt prev time
    by_cases loop : P.tx i = v
    . have start_le : start i <= finish i := by linarith [h.speed i, (dist_nonneg : 0 <= dist (P.tx i) (P.rx i))]
      exact ih j lt (prev.trans loop) (time.trans (start_le.trans bytime))
    by_contra diff
    have reach := deadline P h (P.tx i) (start i) (a := a) (b := b)
      (Exists.intro j (And.intro prev (And.intro time diff)))
    have rate := h.speed i
    rw [dest] at rate
    linarith only [fast _ src loop, reach, rate, bytime]

end Time
end Observer.CausalCost
