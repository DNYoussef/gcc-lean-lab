import ClockFilter

/-! Directed reconstruction error for a single record. Tests include
all randomized binary decisions, in units of probability. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Translation
open DualReading ClockFilter Pulse

structure Law (X : Type) [Fintype X] where
  mass : X -> Real
  pos : forall x, 0 <= mass x
  total : Finset.univ.sum mass = 1

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z]

def mean (L : Law X) (f : X -> Prob) : Real :=
  Finset.univ.sum fun x => L.mass x * (f x).val

def pull (K : X -> Law Y) (f : Y -> Prob) (x : X) : Prob :=
  Subtype.mk (mean (K x) f) (by
    constructor
    . exact Finset.sum_nonneg fun y _ => mul_nonneg ((K x).pos y) (f y).property.1
    . exact (Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
        mul_le_of_le_one_right ((K x).pos y) (f y).property.2)).trans_eq (K x).total)

def chain (K : X -> Law Y) (J : Y -> Law Z) (x : X) : Law Z where
  mass z := Finset.univ.sum fun y => (K x).mass y * (J y).mass z
  pos z := Finset.sum_nonneg fun y _ => mul_nonneg ((K x).pos y) ((J y).pos z)
  total := by
    rw [Finset.sum_comm]
    simp_rw [<- Finset.mul_sum, Law.total, mul_one]
    exact (K x).total

def Simulates (A : S -> Law X) (B : S -> Law Y) (e : Real) : Prop :=
  Exists fun K : X -> Law Y => forall s f,
    |mean (A s) (pull K f) - mean (B s) f| <= e

theorem compose {A : S -> Law X} {B : S -> Law Y} {C : S -> Law Z} {e d : Real}
    (h : Simulates A B e) (g : Simulates B C d) : Simulates A C (e+d) := by
  cases h; rename_i K hK
  cases g; rename_i J hJ
  refine Exists.intro (chain K J) (fun s f => ?_)
  have eq : pull (chain K J) f = pull K (pull J f) := by
    funext x
    apply Subtype.ext
    change mean (chain K J x) f = mean (K x) (pull J f)
    simp only [mean, chain, pull, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [eq]
  exact (abs_sub_le _ (mean (B s) (pull J f)) _).trans
    (add_le_add (hK s (pull J f)) (hJ s f))

/-- Two endpoint hypotheses with possibly unequal prior weights. -/
def score (A : S -> Law X) (l h : S) (f : X -> Prob) (a b : Real) :=
  a * mean (A h) f - b * mean (A l) f

theorem decision {A : S -> Law X} {B : S -> Law Y} {e a b : Real}
    (sim : Simulates A B e) (l h : S) (f : Y -> Prob) (ha : 0 <= a) (hb : 0 <= b) :
    Exists fun g => score B l h f a b <= score A l h g a b + (a+b)*e := by
  cases sim; rename_i K k
  refine Exists.intro (pull K f) ?_
  unfold score
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (k h f)).1 ha,
    mul_le_mul_of_nonneg_left (abs_le.mp (k l f)).2 hb]

/-- Symbols 0, 1 and 2 mean yes, accepted no and rejected.
The chance of a non-yes starts at a and ends at b. The rejection
probability starts at zero and ends at c. -/
structure Split where
  a : Real
  b : Real
  c : Real
  low : 0 <= a
  rise : a < b
  high : b <= 1
  start : 0 <= c
  cap : c <= b

def lo : Prob := Subtype.mk 0 (by norm_num)
def hi : Prob := Subtype.mk 1 (by norm_num)

variable (w : Split)

def u (p : Prob) := mix w.a w.b p

def triple (v r : Real) (hv : v <= 1) (hr : 0 <= r) (hc : r <= v) : Law (Fin 3) where
  mass := ![1-v, v-r, r]
  pos i := by fin_cases i <;> simp <;> linarith
  total := by simp [Fin.sum_univ_succ]

private theorem rangeU (p : Prob) : w.c*p.val <= u w p /\ u w p <= 1 := by
  unfold u mix
  constructor <;> nlinarith [p.property.1,p.property.2,w.low,w.rise,w.high,w.cap]

def full (p : Prob) := triple (u w p) (w.c*p.val) (rangeU w p).2
  (mul_nonneg w.start p.property.1) (rangeU w p).1

def bit (p : Prob) : Law Bool where
  mass i := if i then u w p else 1-u w p
  pos i := by
    cases i
    . exact sub_nonneg.mpr (rangeU w p).2
    . exact (mul_nonneg w.start p.property.1).trans (rangeU w p).1
  total := by simp

private theorem full_mean (p : Prob) (f : Fin 3 -> Prob) :
    mean (full w p) f = (1-u w p)*(f 0).val +
      (u w p-w.c*p.val)*(f 1).val + w.c*p.val*(f 2).val := by
  simp [mean, full, triple, Fin.sum_univ_succ, add_assoc]

private theorem bit_mean (p : Prob) (f : Bool -> Prob) :
    mean (bit w p) f = (1-u w p)*(f false).val + u w p*(f true).val := by
  simp [mean, bit, add_comm]

def alarm : Fin 3 -> Prob := ![lo, lo, hi]

theorem compressed_bound (g : Bool -> Prob) :
    score (bit w) lo hi g w.a w.b <= 0 := by
  simp only [score, bit_mean, u, mix, lo, hi]
  linarith only [mul_nonneg (sub_nonneg.mpr w.rise.le) (g false).property.1]

theorem alarm_gain : score (full w) lo hi alarm w.a w.b = w.a*w.c := by
  simp [score, full_mean, alarm, lo, hi]

/-- With equal priors and w.c <= w.b - w.a, the bit attains the full optimum. -/
theorem equal_prior (slope : w.c <= w.b-w.a) (f : Fin 3 -> Prob) :
    score (full w) lo hi f 1 1 <=
      score (bit w) lo hi (fun i => if i then hi else lo) 1 1 := by
  simp [score, full_mean, bit_mean, hi, lo, u, mix]
  linarith only [mul_nonneg (sub_nonneg.mpr w.rise.le) (f 0).property.1,
    mul_le_of_le_one_right (sub_nonneg.mpr slope) (f 1).property.2,
    mul_le_of_le_one_right w.start (f 2).property.2]

def loss := w.a*w.c/(w.a+w.b)

private theorem denom : 0 < w.a+w.b := by linarith [w.low,w.rise]

/-- Sharp directed error. One kernel works throughout the interval. -/
theorem recover_iff (e : Real) : Simulates (bit w) (full w) e <-> loss w <= e := by
  have pos := denom w
  constructor
  . intro sim
    cases decision sim lo hi alarm w.low (w.low.trans w.rise.le)
    rename_i g h
    rw [alarm_gain] at h
    unfold loss
    apply le_of_mul_le_mul_right _ pos
    field_simp
    linarith only [h,compressed_bound w g]
  intro bound
  let q := w.c/(w.a+w.b)
  have hq : 0 <= q := div_nonneg w.start pos.le
  have q1 : q <= 1 := (div_le_one pos).mpr (by linarith [w.low,w.cap])
  let K : Bool -> Law (Fin 3) := fun i =>
    if i then triple 1 q le_rfl hq q1 else triple 0 0 zero_le_one le_rfl le_rfl
  refine Exists.intro K (fun p f => ?_)
  have diff : mean (bit w p) (pull K f) - mean (full w p) f =
      (u w p*q-w.c*p.val)*((f 2).val-(f 1).val) := by
    rw [bit_mean,full_mean]
    simp [pull,mean,K,triple,Fin.sum_univ_succ]
    ring
  have fac : u w p*q-w.c*p.val = loss w*(1-2*p.val) := by
    unfold u mix loss
    dsimp [q]
    field_simp
    ring
  rw [diff,fac,abs_mul,abs_mul,abs_of_nonneg (show 0 <= loss w from
    div_nonneg (mul_nonneg w.low w.start) pos.le)]
  have h : |1-2*p.val| <= 1 := abs_le.mpr (by constructor <;> linarith [p.property.1,p.property.2])
  have k : |(f 2).val-(f 1).val| <= 1 := abs_le.mpr (by
    constructor <;> linarith [(f 2).property.1,(f 2).property.2,(f 1).property.1,(f 1).property.2])
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (div_nonneg (mul_nonneg w.low w.start) pos.le)
    ((mul_le_of_le_one_right (abs_nonneg _) k).trans h)).trans bound

def binaryLaw (p : Prob) : Law Bool where
  mass i := if i then p.val else 1-p.val
  pos i := by cases i; exact sub_nonneg.mpr p.property.2; exact p.property.1
  total := by simp

theorem forget : Simulates (full w) (bit w) 0 := by
  refine Exists.intro (fun i => binaryLaw (if i = 0 then lo else hi)) (fun p f => ?_)
  rw [full_mean,bit_mean]
  simp [pull,mean,binaryLaw,lo,hi]
  ring

/-- The optimal one-copy filter on the clock example. Record 0 is
yes. The saved bit distinguishes 0 from the union of 1 and 2. -/
def clock : Split := Split.mk (1/4) (7/16) (1/8)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem clock_realized :
    Exists fun F => Matches exampleWindow F /\ forall p,
      (full clock p).mass 0 = signal F.yes p /\
      (full clock p).mass 2 = 1-signal F.keep p := by
  cases attainable exampleWindow
  rename_i F h
  refine Exists.intro F (And.intro h.1 (fun p => ?_))
  have g := (div_eq_iff (h.1 p).1.ne').mp (h.1 p).2
  have nz : 0 < rate (mix exampleWindow.low exampleWindow.high p) exampleWindow.outer := by
    norm_num [exampleWindow,mix,rate,Radiation.metric]
    linarith [p.property.2]
  have cancel (a b c : Real) (hb : 0 < b) : a/b*(b/c) = a/c := by
    rw [<- mul_div_assoc]
    congr 1
    field_simp
  rw [g,h.2,reading,ratio,cancel _ _ _ nz]
  change 1-u clock p = _ /\ clock.c*p.val = _
  norm_num [clock,u,exampleWindow,mix,rate,Radiation.metric]
  constructor <;> ring

theorem clock_gap (e : Real) :
    Simulates (bit clock) (full clock) e <-> 1/22 <= e := by
  rw [recover_iff]
  norm_num [loss,clock]

/-- For the right Unruh mode the unobserved tag distinguishes
a particle from an excited reading of the vacuum. -/
def rightMode (t : Real) (ht : 1/2 <= t) (ht1 : t <= 1) : Split :=
  Split.mk (1-t) 1 1 (by linarith) (by linarith) le_rfl zero_le_one le_rfl

theorem right_loss (t : Real) (ht : 1/2 <= t) (ht1 : t <= 1) (e : Real) :
    Simulates (bit (rightMode t ht ht1)) (full (rightMode t ht ht1)) e <-> (1-t)/(2-t) <= e := by
  rw [recover_iff]
  unfold loss
  dsimp [rightMode]
  rw [mul_one,show 1-t+1 = 2-t by ring]

end Observer.Translation

/-! Martin-Martinez, Garay and Leon (1006.1394), Eqs. 54-56 and 60-63.
Assume the static near-horizon mode law. The common positive frequency
scale includes the mass. These are population quantities. -/
namespace Observer.Horizon
open Translation Pulse

def quiet (x : Real) := Real.exp x / (1+Real.exp x)

theorem tangent_law (x : Real) :
    quiet x = 1/(1+Real.exp (-x/2)^2) := by
  rw [<- Real.exp_nat_mul, show ((2 : Nat) : Real)*(-x/2) = -x by ring, Real.exp_neg]
  unfold quiet
  field_simp
  ring

def mode (x : Real) (h : 0 <= x) : Split :=
  rightMode (quiet x) (by
    have e := Real.one_le_exp_iff.mpr h
    unfold quiet
    field_simp
    linarith) (by
    unfold quiet
    exact (div_le_one (by positivity)).mpr (by linarith))

/-- Group the squared amplitudes of Eqs. 54 and 55 by spin up
outside and its spin-down partner in the other region. The three
classes are no up, up with partner and up without partner. -/
theorem partners (x : Real) (h : 0 <= x) (p : DualReading.Prob) :
    let t := quiet x
    let L := full (mode x h) p
    L.mass 0 = (1-p.val)*(t^2+t*(1-t)) /\
    L.mass 1 = (1-p.val)*(t*(1-t)+(1-t)^2) /\
    L.mass 2 = p.val*(t+(1-t)) /\
    (bit (mode x h) p).mass true = p.val+(1-p.val)*(1-t) := by
  intro t L
  change 1-u (mode x h) p = _ /\ u (mode x h) p-1*p.val = _ /\
    1*p.val = _ /\ u (mode x h) p = _
  simp only [t,u,mode,rightMode,ClockFilter.mix]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)) <;> ring

def errorAt (x : Real) := 1/(2+Real.exp x)

theorem exact_error (x : Real) (h : 0 <= x) (e : Real) :
    Simulates (bit (mode x h)) (full (mode x h)) e <-> errorAt x <= e := by
  unfold mode
  simp only [right_loss]
  have k : 0 < 2-quiet x := by
    unfold quiet
    field_simp
    linarith [Real.exp_pos x]
  suffices g : (1-quiet x)/(2-quiet x) = errorAt x by rw [g]
  apply (div_eq_iff k.ne').mpr
  unfold quiet errorAt
  field_simp
  ring

def record (m r scale : Real) := errorAt (scale * Real.sqrt (rate m r))
def recover (d : Real) := Real.log (1/d-2)

theorem invert (x : Real) : recover (errorAt x) = x := by
  simp [recover,errorAt]

private theorem outside {m r : Real} (hm : 0 < m) (hr : 2*m < r) :
    0 < rate m r := by
  have h : 0 < r := by linarith
  simp only [rate,Radiation.metric]
  field_simp
  linarith

/-- Two optimal reconstruction errors determine the mass without
knowing the common frequency scale. Reuse the existing clock decoder. -/
theorem two_radii {m r s k : Real} (hm : 0 < m) (hr : 2*m < r)
    (hs : r < s) (hk : 0 < k) :
    let q := (recover (record m r k))^2 / (recover (record m s k))^2
    q = ratio m r s /\ decode q r s = m := by
  intro q
  have a : q = ratio m r s := by
    unfold q record ratio
    rw [invert,invert,mul_pow,mul_pow,Real.sq_sqrt (outside hm hr).le,
      Real.sq_sqrt (outside hm (hr.trans hs)).le]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hk.ne')
  rw [a]
  exact And.intro rfl (clock_pair (by linarith) hs hr)

/-- A single radius cannot distinguish any two admissible masses
when the frequency scale is free. -/
theorem compensate {m r x : Real} (hm : 0 < m) (hr : 2*m < r) (hx : 0 < x) :
    Exists fun k => 0 < k /\ record m r k = errorAt x := by
  have p := Real.sqrt_pos.mpr (outside hm hr)
  refine Exists.intro _ (And.intro (div_pos hx p) ?_)
  unfold record
  congr 1
  field_simp

end Observer.Horizon

/-! Bruschi et al. (1007.4670), Eqs. 63-71. Order 00,01,10,11
for region I particle and antiparticle occupations. The coefficient u
is the squared weight of the right Unruh mode. -/
namespace Observer.Acceleration
open Translation DualReading

structure Mode where
  t : Real
  u : Real
  thermal : 1/2 <= t
  cold : t <= 1
  left : 0 <= u
  right : u <= 1

variable (m : Mode)
def q := 1-m.t
def A := m.t*m.u
def B := q m*(1-m.u)
def D := A m+B m

private theorem facts : 0 <= m.t /\ 0 <= q m /\ 0 <= A m /\ 0 <= B m /\
    0 <= D m - m.t*q m := by
  have t : 0 <= m.t := by linarith [m.thermal]
  have s : 0 <= q m := sub_nonneg.mpr m.cold
  refine And.intro t (And.intro s (And.intro (mul_nonneg t m.left)
    (And.intro (mul_nonneg s (sub_nonneg.mpr m.right)) ?_)))
  unfold D A B q
  linarith [sq_nonneg (1-m.t),mul_nonneg (show 0 <= 2*m.t-1 by linarith [m.thermal]) m.left]

def vacuum : Law (Fin 4) where
  mass := ![m.t^2,m.t*q m,m.t*q m,(q m)^2]
  pos i := by
    have f := facts m
    fin_cases i <;> simp [mul_nonneg f.1 f.2.1, sq_nonneg]
  total := by simp [Fin.sum_univ_succ,q]; ring

def particle : Law (Fin 4) where
  mass := ![(1-m.u)*m.t,0,m.u*m.t+(1-m.u)*q m,m.u*q m]
  pos i := by
    have f := facts m
    have l := sub_nonneg.mpr m.right
    have r := m.left
    have t := f.1
    have s := f.2.1
    fin_cases i <;> simp <;> positivity
  total := by simp [Fin.sum_univ_succ,q]; ring

def gap (f : Fin 4 -> Prob) := mean (particle m) f - mean (vacuum m) f

def count : Fin 4 -> Prob := ![lo,lo,hi,hi]
def absent : Fin 4 -> Prob := ![hi,lo,hi,lo]

theorem counts : gap m count = A m /\ gap m absent = B m := by
  simp [gap,mean,particle,vacuum,Fin.sum_univ_succ,count,absent,lo,hi,A,B,q]
  constructor <;> ring

theorem right_view (hu : m.u = 1) (p : Prob) :
    (bit (rightMode m.t m.thermal m.cold) p).mass true =
    (1-p.val)*mean (vacuum m) count+p.val*mean (particle m) count := by
  simp [bit,u,ClockFilter.mix,rightMode,mean,vacuum,particle,Fin.sum_univ_succ,count,lo,hi,q,hu]
  ring_nf
  simp

/-- Omkar et al., The Unruh effect interpreted as a quantum noise channel, arXiv:1408.1477, Eq. (25). Here we check the occupied entry for the maximally mixed input, right mode and infinite acceleration. -/
theorem mixed (ht : m.t = 1/2) (hu : m.u = 1) :
    (mean (vacuum m) count + mean (particle m) count)/2 = 3/4 := by
  norm_num [mean,vacuum,particle,Fin.sum_univ_succ,count,lo,hi,q,ht,hu]

private theorem expand (f : Fin 4 -> Prob) :
    gap m f = (m.t*q m-A m)*(f 0).val - m.t*q m*(f 1).val +
      (D m-m.t*q m)*(f 2).val + (m.t*q m-B m)*(f 3).val := by
  simp [gap,mean,vacuum,particle,Fin.sum_univ_succ,D,A,B,q]
  ring

/-- Optimization includes randomized decisions on all four counts. -/
theorem occupation (f : Fin 4 -> Prob) : gap m f <= max (A m) (B m) := by
  rw [expand]
  have v := facts m
  have y := mul_nonneg (mul_nonneg v.1 v.2.1) (f 1).property.1
  have z := mul_le_of_le_one_right v.2.2.2.2 (f 2).property.2
  unfold D at z
  unfold D
  by_cases h : q m <= m.u
  . apply le_trans _ (le_max_left _ _)
    have i : m.t*q m <= A m := mul_le_mul_of_nonneg_left h v.1
    have j : B m <= m.t*q m := by
      unfold B
      rw [mul_comm m.t]
      exact mul_le_mul_of_nonneg_left (by unfold q at h; linarith) v.2.1
    linarith only [z,y,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr i) (f 0).property.1,
      mul_le_of_le_one_right (sub_nonneg.mpr j) (f 3).property.2]
  . apply le_trans _ (le_max_right _ _)
    have i : A m <= m.t*q m := mul_le_mul_of_nonneg_left (le_of_not_ge h) v.1
    have j : m.t*q m <= B m := by
      unfold B
      rw [mul_comm m.t]
      exact mul_le_mul_of_nonneg_left (by unfold q at h; linarith) v.2.1
    linarith only [z,y,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr j) (f 3).property.1,
      mul_le_of_le_one_right (sub_nonneg.mpr i) (f 0).property.2]

/-- Real binary effects restricted to the entries seen in Eq. 71.
The coherence phase is fixed so the even off-diagonal is negative.
The odd entries are diagonal. -/
def form (f : Fin 4 -> Prob) (z a b : Real) :=
  a^2*(f 0).val + 2*z*a*b + b^2*(f 3).val

structure Effect where
  f : Fin 4 -> Prob
  z : Real
  valid : forall a b, 0 <= form f z a b /\ form f z a b <= a^2+b^2

def gain (E : Effect) := gap m E.f - 2*E.z*Real.sqrt (A m)*Real.sqrt (B m)

/-- Born probability in the excited branch. The two even-sector
amplitudes have opposite signs. -/
def excited (E : Effect) := form E.f E.z (Real.sqrt ((1-m.u)*m.t))
    (-Real.sqrt (m.u*q m)) + (m.u*m.t+(1-m.u)*q m)*(E.f 2).val

theorem probability (E : Effect) :
    (0 <= excited m E /\ excited m E <= 1) /\
    gain m E = excited m E - mean (vacuum m) E.f := by
  have v := facts m
  have h := sub_nonneg.mpr m.right
  have a := mul_nonneg h v.1
  have b := mul_nonneg m.left v.2.1
  have c := add_nonneg (mul_nonneg m.left v.1) (mul_nonneg h v.2.1)
  have r := E.valid (Real.sqrt ((1-m.u)*m.t)) (-Real.sqrt (m.u*q m))
  rw [neg_sq,Real.sq_sqrt a,Real.sq_sqrt b] at r
  unfold excited
  constructor
  . constructor
    . exact add_nonneg r.1 (mul_nonneg c (E.f 2).property.1)
    . have total : (1-m.u)*m.t + m.u*q m + (m.u*m.t+(1-m.u)*q m) = 1 := by
        unfold q
        ring
      linarith only [r.2,total,mul_le_of_le_one_right c (E.f 2).property.2]
  . have k : Real.sqrt ((1-m.u)*m.t)*Real.sqrt (m.u*q m) =
        Real.sqrt (A m)*Real.sqrt (B m) := by
      rw [<- Real.sqrt_mul a,<- Real.sqrt_mul v.2.2.1]
      unfold A B
      congr 1
      ring
    rw [gain,gap,form,neg_sq,Real.sq_sqrt a,Real.sq_sqrt b]
    simp [mean,particle,Fin.sum_univ_succ]
    linarith only [congrArg (fun s => E.z*s) k]

private theorem block (E : Effect) :
    gain m E = m.t*q m*((E.f 0).val+(E.f 3).val)
      - form E.f E.z (Real.sqrt (A m)) (Real.sqrt (B m))
      - m.t*q m*(E.f 1).val + (D m-m.t*q m)*(E.f 2).val := by
  rw [gain,expand,form,Real.sq_sqrt (facts m).2.2.1,Real.sq_sqrt (facts m).2.2.2.1]
  ring

theorem coherent_bound (E : Effect) : gain m E <= D m := by
  have v := facts m
  have y := mul_nonneg (mul_nonneg v.1 v.2.1) (E.f 1).property.1
  have z := mul_le_of_le_one_right v.2.2.2.2 (E.f 2).property.2
  have a := (E.valid (Real.sqrt (A m)) (Real.sqrt (B m))).1
  have b := (E.valid (Real.sqrt (B m)) (-Real.sqrt (A m))).2
  have iden : form E.f E.z (Real.sqrt (A m)) (Real.sqrt (B m)) +
      form E.f E.z (Real.sqrt (B m)) (-Real.sqrt (A m)) =
      D m * ((E.f 0).val+(E.f 3).val) := by
    unfold D form
    rw [neg_sq,Real.sq_sqrt v.2.2.1,Real.sq_sqrt v.2.2.2.1]
    ring
  rw [neg_sq,Real.sq_sqrt v.2.2.1,Real.sq_sqrt v.2.2.2.1,add_comm (B m)] at b
  change _ <= D m at b
  rw [block]
  rcases le_total ((E.f 0).val+(E.f 3).val) 1 with h|h
  . linarith only [y,z,a,mul_le_of_le_one_right (mul_nonneg v.1 v.2.1) h]
  . linarith only [y,z,b,iden,mul_nonneg v.2.2.2.2 (sub_nonneg.mpr h)]

/-- The even part projects onto the vector orthogonal to (x,y).
The odd part accepts exactly 10. -/
private theorem projection (x y : Real) (d : 0 < x^2+y^2) :
    Exists fun E : Effect => form E.f E.z x y = 0 /\
      (E.f 0).val+(E.f 3).val = 1 /\ (E.f 1).val = 0 /\ (E.f 2).val = 1 := by
  let a : Prob := Subtype.mk (y^2/(x^2+y^2))
    (And.intro (div_nonneg (sq_nonneg _) d.le) ((div_le_one d).mpr (by nlinarith)))
  let b : Prob := Subtype.mk (x^2/(x^2+y^2))
    (And.intro (div_nonneg (sq_nonneg _) d.le) ((div_le_one d).mpr (by nlinarith)))
  let f : Fin 4 -> Prob := ![a,lo,hi,b]
  let z := -x*y/(x^2+y^2)
  have expr (r s : Real) : form f z r s = (y*r-x*s)^2/(x^2+y^2) := by
    change r^2*(y^2/(x^2+y^2))+2*z*r*s+s^2*(x^2/(x^2+y^2)) = _
    dsimp [z]
    field_simp
    ring
  have valid (r s : Real) : 0 <= form f z r s /\ form f z r s <= r^2+s^2 := by
    rw [expr]
    refine And.intro (div_nonneg (sq_nonneg _) d.le) ?_
    apply le_of_mul_le_mul_right _ d
    field_simp
    nlinarith only [sq_nonneg (x*r+y*s)]
  refine Exists.intro (Effect.mk f z valid) (And.intro ?_ (And.intro ?_ (And.intro rfl rfl)))
  . change form f z x y = 0
    rw [expr,mul_comm y x,sub_self]
    simp
  . change y^2/(x^2+y^2)+x^2/(x^2+y^2) = 1
    field_simp
    ring

theorem coherent_best : Exists fun E => gain m E = D m := by
  have v := facts m
  have i := Real.sq_sqrt v.2.2.1
  have j := Real.sq_sqrt v.2.2.2.1
  by_cases h : D m = 0
  . let E := Effect.mk (fun _ => lo) 0 (by
      intro a b
      simp [form,lo]
      positivity)
    refine Exists.intro E ?_
    simp [gain,E,lo,gap,mean,h]
  have d : 0 < D m := lt_of_le_of_ne (add_nonneg v.2.2.1 v.2.2.2.1) (Ne.symm h)
  cases projection (Real.sqrt (A m)) (Real.sqrt (B m)) (by rw [i,j]; exact d)
  rename_i E g
  refine Exists.intro E ?_
  rw [block,g.1,g.2.1,g.2.2.1,g.2.2.2]
  ring

/-- Any randomized simulation from occupation records of even this
one optimal coherent decision must err if both weights are positive. -/
theorem missing (f : Fin 4 -> Prob) (e : Real) (p r : Real)
    (opt : r-p = D m)
    (vac : |mean (vacuum m) f-p| <= e)
    (exc : |mean (particle m) f-r| <= e) :
    min (A m) (B m) <= 2*e := by
  have lim := occupation m f
  unfold gap at lim
  unfold D at opt
  linarith only [lim,opt,(abs_le.mp vac).2,(abs_le.mp exc).1,min_add_max (A m) (B m)]

end Observer.Acceleration
