import Pulse
import CopyProbe
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-! Raw squared clock-rate ratios versus one-copy two-rebit statistics.
The numerator is an accepted yes event. The denominator counts all
accepted outcomes. Both effects are fixed across the mixture family. -/
set_option autoImplicit false
noncomputable section
namespace Observer.ClockFilter
open DualReading UnifiedProbe Pulse QuantumInfo QuantumInfo.Pair Matrix

structure Window where
  low : Real
  high : Real
  inner : Real
  outer : Real
  nonneg : 0 <= low
  varies : low < high
  outside : 2*high < inner
  distinct : inner < outer

def mix (a b : Real) (p : Prob) := (1-p.val)*a + p.val*b
def signal (F : Binary) (p : Prob) := trace ((state p).val * F.val)
def reading (w : Window) (p : Prob) := ratio (mix w.low w.high p) w.inner w.outer

/-- The three effects are yes, accepted no and rejected. -/
structure Filter where
  yes : Binary
  keep : Binary
  nested : (keep.val - yes.val).PosSemidef

def Matches (w : Window) (F : Filter) : Prop :=
  forall p, 0 < signal F.keep p /\ signal F.yes p / signal F.keep p = reading w p

variable (w : Window)

theorem affine (F : Binary) (p : Prob) :
    signal F p = mix (endpoint F false).val (endpoint F true).val p := by
  rw [signal, expectation, parameter_state, response, mix, add_comm]

/-- The mass interpolation includes any fixed nonzero emission fraction. -/
theorem pulse_mass (b g : Real) (f : Real -> Real) (t : Real) (p : Prob) :
    mass b g p f t = mix (b+g-g*f t) (b+g-g*f t/2) p := by
  unfold mass mix emitted
  ring

private theorem limits {m : Real} (lo : w.low <= m) (hi : m <= w.high) :
    0 < rate m w.inner /\ rate m w.inner <= rate m w.outer /\
      rate m w.outer <= rate w.low w.outer := by
  have h := w.nonneg
  have k := w.varies
  have hr := w.outside
  have hs := w.distinct
  have a : 0 < w.inner := by linarith
  have b := a.trans hs
  simp only [rate, Radiation.metric]
  refine And.intro ?_ (And.intro ?_ ?_)
  . field_simp
    linarith
  . field_simp
    nlinarith
  . field_simp
    linarith

private theorem base : 0 < rate w.low w.outer := by
  have h := limits w le_rfl w.varies.le
  exact h.1.trans_le h.2.1

private theorem bounds (p : Prob) :
    w.low <= mix w.low w.high p /\ mix w.low w.high p <= w.high := by
  unfold mix
  constructor <;> nlinarith [p.property.1,p.property.2,w.varies]

private theorem build (a b c d : Prob) (h : a.val <= c.val) (k : b.val <= d.val) :
    ((binary c d).val - (binary a b).val).PosSemidef := by
  have pos := ((effect_positive true).smul (sub_nonneg.mpr h)).add
    ((effect_positive false).smul (sub_nonneg.mpr k))
  simp only [binary, add_sub_add_comm]
  simpa only [sub_smul] using pos

/-- One fixed three-outcome measurement realizes the raw ratio. -/
theorem attainable : Exists fun F : Filter => Matches w F /\
    forall p, signal F.keep p = rate (mix w.low w.high p) w.outer / rate w.low w.outer := by
  let k := rate w.low w.outer
  have pos : 0 < k := base w
  have h := limits w w.varies.le le_rfl
  have l := limits w le_rfl w.varies.le
  let a : Prob := Subtype.mk (rate w.high w.inner/k)
    (And.intro (div_nonneg h.1.le pos.le) ((div_le_one pos).mpr (h.2.1.trans h.2.2)))
  let b : Prob := Subtype.mk (rate w.low w.inner/k)
    (And.intro (div_nonneg l.1.le pos.le) ((div_le_one pos).mpr l.2.1))
  let c : Prob := Subtype.mk (rate w.high w.outer/k)
    (And.intro (div_nonneg (h.1.le.trans h.2.1) pos.le) ((div_le_one pos).mpr h.2.2))
  let d : Prob := Subtype.mk (rate w.low w.outer/k)
    (And.intro (div_nonneg pos.le pos.le) ((div_le_one pos).mpr le_rfl))
  let F : Filter := Filter.mk (binary a b) (binary c d)
    (build a b c d (div_le_div_of_nonneg_right h.2.1 pos.le)
      (div_le_div_of_nonneg_right l.2.1 pos.le))
  have rate_mix (p : Prob) (r : Real) :
      mix (rate w.low r/k) (rate w.high r/k) p = rate (mix w.low w.high p) r / k := by
    unfold rate Radiation.metric mix
    ring
  have den (p : Prob) : signal F.keep p = rate (mix w.low w.high p) w.outer / k := by
    rw [affine]
    dsimp only [F]
    rw [(binary_endpoints c d).1, (binary_endpoints c d).2]
    exact rate_mix p _
  refine Exists.intro F (And.intro ?_ den)
  intro p
  have m := bounds w p
  have z := limits w m.1 m.2
  rw [den]
  refine And.intro (div_pos (z.1.trans_le z.2.1) pos) ?_
  rw [affine]
  dsimp only [F]
  rw [(binary_endpoints a b).1, (binary_endpoints a b).2]
  dsimp only [a,b]
  rw [rate_mix]
  unfold reading ratio
  have hp := z.1.trans_le z.2.1
  field_simp


/-- Agreement at the two endpoints and their midpoint forces
proportional denominators, unless the target ratio is constant. -/
private theorem rigidity {u v a b c d x y : Real}
    (distinct : Ne (x*d) (y*c))
    (h : forall p, mix u v p * mix c d p = mix x y p * mix a b p) :
    a*d = b*c := by
  have l := h (Subtype.mk 0 (by norm_num))
  have r := h (Subtype.mk 1 (by norm_num))
  have m := h (Subtype.mk (1/2) (by norm_num))
  norm_num [mix] at l r m
  have cross : u*d+v*c = x*b+y*a := by linarith
  apply sub_eq_zero.mp
  have z : (a*d-b*c)*(x*d-y*c) = 0 := by
    linarith only [congrArg (fun z => z*c*d) cross, congrArg (fun z => z*d^2) l,
      congrArg (fun z => z*c^2) r]
  exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr distinct)

private theorem contrast :
    Ne (rate w.low w.inner * rate w.high w.outer)
      (rate w.high w.inner * rate w.low w.outer) := by
  have hr : 0 < w.inner := by linarith [w.nonneg,w.varies,w.outside]
  have hs := hr.trans w.distinct
  intro eq
  have z := mul_pos (sub_pos.mpr w.varies) (sub_pos.mpr w.distinct)
  simp only [rate, Radiation.metric] at eq
  field_simp at eq
  linarith

/-- Any matching fixed pair of effects has the same relative acceptance
curve on this state family, up to an overall scale. This does not
identify the measurement operators. -/
theorem forced (F : Filter) (h : Matches w F) (p : Prob) :
    signal F.keep p = (endpoint F.keep false).val *
      (rate (mix w.low w.high p) w.outer / rate w.low w.outer) := by
  have lin (r : Real) (q : Prob) :
      rate (mix w.low w.high q) r = mix (rate w.low r) (rate w.high r) q := by
    unfold rate Radiation.metric mix
    ring
  have eq := rigidity (a := (endpoint F.keep false).val) (b := (endpoint F.keep true).val)
    (u := (endpoint F.yes false).val) (v := (endpoint F.yes true).val) (contrast w)
    (by
      intro q
      have m := bounds w q
      have z := limits w m.1 m.2
      have e := (div_eq_div_iff (h q).1.ne' (z.1.trans_le z.2.1).ne').mp (h q).2
      rw [affine, affine, lin, lin] at e
      exact e)
  rw [affine, lin]
  have hv := base w
  unfold mix
  field_simp
  linarith only [congrArg (fun z => p.val*z) eq]

theorem upper (F : Filter) (h : Matches w F) (p : Prob) :
    signal F.keep p <= rate (mix w.low w.high p) w.outer / rate w.low w.outer := by
  have m := bounds w p
  have z := limits w m.1 m.2
  rw [forced w F h p]
  exact mul_le_of_le_one_left (div_pos (z.1.trans_le z.2.1) (base w)).le
    (endpoint F.keep false).property.2


/-- At the high-mass endpoint every matching filter must discard
a strictly positive fraction, even for exact noiseless clocks. -/
theorem rejection (F : Filter) (h : Matches w F) :
    signal F.keep (Subtype.mk 1 (by norm_num)) < 1 := by
  apply lt_of_le_of_lt (upper w F h _) _
  have hr : 0 < w.outer := by linarith [w.nonneg,w.varies,w.outside,w.distinct]
  apply (div_lt_one (base w)).mpr
  simp only [mix, sub_self, zero_mul, zero_add, one_mul, rate, Radiation.metric]
  field_simp
  linarith [w.varies]

open Polynomial
private def line (a b : Real) : Polynomial Real := (1-X)*C a + X*C b

/-- The pole is outside the state interval. It is used only to
contradict a polynomial identity, never as a physical input. -/
theorem nonpolynomial (P : Polynomial Real) :
    Not (forall p : Prob, eval p.val P = reading w p) := by
  intro h
  let L := fun r => line (rate w.low r) (rate w.high r)
  have ident : P * L w.outer = L w.inner := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (0:Real) < 1 by norm_num)).mono
    intro x hx
    let p : Prob := Subtype.mk x hx
    have evalL (r : Real) : eval x (L r) = rate (mix w.low w.high p) r := by
      simp only [L, line, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C,
        mix, p, rate, Radiation.metric]
      ring
    change eval x (P * L w.outer) = eval x (L w.inner)
    rw [eval_mul, evalL, evalL]
    have m := bounds w p
    have z := limits w m.1 m.2
    exact (eq_div_iff (z.1.trans_le z.2.1).ne').mp (h p)
  have hr : 0 < w.outer := by linarith [w.nonneg,w.varies,w.outside,w.distinct]
  have nz : Ne (rate w.low w.outer - rate w.high w.outer) 0 := by
    apply ne_of_gt
    simp only [rate, Radiation.metric]
    field_simp
    linarith [w.varies]
  let x := rate w.low w.outer / (rate w.low w.outer - rate w.high w.outer)
  have pole : eval x (L w.outer) = 0 := by
    simp only [L, line, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, x]
    field_simp
    ring
  have zero := congrArg (eval x) ident
  rw [eval_mul, pole, mul_zero] at zero
  simp only [L, line, eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, x] at zero
  field_simp at zero
  apply contrast w
  linarith

/-- Even an unrestricted fixed joint observable on any fixed finite
batch of independent copies cannot give this expectation directly. -/
theorem no_batch (I : Type) [Fintype I] [DecidableEq I]
    (A : Matrix (Prod (Lab I) (Lab I)) (Prod (Lab I) (Lab I)) Real) :
    Not (forall p : Prob,
      trace (CopyProbe.batch I (state p).val * A) = reading w p) := by
  intro h
  let entry := fun (x y : Prod (Lab I) (Lab I)) (i : I) =>
    X * C (rho true (x.1 i, x.2 i) (y.1 i, y.2 i)) +
    (1-X) * C (rho false (x.1 i, x.2 i) (y.1 i, y.2 i))
  let P : Polynomial Real := Finset.univ.sum fun x => Finset.univ.sum fun y =>
    (Finset.univ.prod (entry x y)) * C (A y x)
  apply nonpolynomial w P
  intro p
  rw [<- h]
  simp only [P, entry, eval_finset_sum, eval_mul, eval_prod, eval_add, eval_sub,
    eval_one, eval_X, eval_C, trace, diag_apply, mul_apply, CopyProbe.batch,
    of_apply, state, Recovery.mixture, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- A fixed source calibration and any nonzero emitted fraction give
the required nonconstant mass window if the clocks are exterior. -/
theorem pulse_window {b g r s : Real} (hb : 0 <= b) (hg : 0 < g)
    (hr : 2*(b+g) < r) (hs : r < s) (f : Real -> Real) (t : Real)
    (lo : 0 < f t) (hi : f t <= 1) :
    Exists fun win : Window => forall p : Prob,
      reading win p = ratio (mass b g p f t) r s := by
  have a := mul_pos hg lo
  have h := mul_le_mul_of_nonneg_left hi hg.le
  refine Exists.intro (Window.mk (b+g-g*f t) (b+g-g*f t/2) r s
    (by linarith) (by linarith) (by linarith) hs) ?_
  intro p
  rw [pulse_mass]
  rfl

/-- Background two, gap one, end of the pulse. Radii eight and twelve. -/
def exampleWindow : Window :=
  Window.mk 2 (5/2) 8 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem acceptance_example :
    let p : Prob := Subtype.mk 1 (by norm_num)
    (forall F, Matches exampleWindow F -> signal F.keep p <= 7/8) /\
    (Exists fun F => Matches exampleWindow F /\ signal F.keep p = 7/8) := by
  intro p
  have q : rate (mix exampleWindow.low exampleWindow.high p) exampleWindow.outer /
      rate exampleWindow.low exampleWindow.outer = 7/8 := by
    norm_num [p,exampleWindow,mix,rate,Radiation.metric]
  constructor
  . exact fun F h => (upper exampleWindow F h p).trans q.le
  cases attainable exampleWindow
  rename_i F h
  exact Exists.intro F (And.intro h.1 ((h.2 p).trans q))

end Observer.ClockFilter
