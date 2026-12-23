import Radiation
import Redistribution

/-! Conditional spherical emission driven by the gate's mean energy
budget. The conversion law, background, timing and observation model
are extra inputs. All masses and times use geometric units. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Pulse
open Observer.DualReading Observer.UnifiedProbe Observer.Interaction
open Observer.Radiation Observer.Radiation.Axis

/-- Send the two non-pointer output channels to outgoing radiation.
Assume conversion with no additional loss, delay or hidden reservoir. -/
def emitted (p : Prob) (g : Real) := g * (1 - p.val/2)

theorem gate_budget (D : Fiber) (g : Real) :
    Redistribution.readout D exchange g g g -
      Matrix.trace (D.val * detector exchange false (level g)) =
      emitted (parameter D) g := by
  rw [Redistribution.readout, total_blind D g g (level g) false exchange
    orthogonal (conserved g), gained, level, emitted, if_neg (by decide : Ne false true)]
  ring

theorem bounds (p : Prob) {g : Real} (hg : 0 < g) :
    g/2 <= emitted p g /\ emitted p g <= g := by
  unfold emitted
  constructor <;> nlinarith [p.property.1, p.property.2]

/-- f is the fraction already emitted at a given retarded time.
b is a non-radiating background. -/
def mass (b g : Real) (p : Prob) (f : Real -> Real) (t : Real) :=
  b + g - emitted p g * f t

theorem positive_exterior (p : Prob) {g b r : Real} (hb : 0 <= b) (hg : 0 < g)
    (hr : 2*(b+g) < r) {f : Real -> Real} {t : Real} (lo : 0 <= f t) (hi : f t <= 1) :
    0 <= mass b g p f t /\ 0 < 1 - 2*mass b g p f t/r := by
  have h := bounds p hg
  have he : 0 <= emitted p g := by linarith [h.1]
  have h1 := mul_le_mul_of_nonneg_left hi he
  have h2 := mul_nonneg he lo
  unfold mass
  constructor
  . linarith [h.2]
  . apply sub_pos.mpr
    have hpos : 0 < r := by linarith
    field_simp
    linarith

theorem curvature (p : Prob) (b g : Real) {r t z s : Real} {f : Real -> Real}
    (hf : HasDerivAt f s t) (hr : 0 < r) (hz : 0 < 1-z^2) (i j : Axis) :
    einstein (mass b g p f) t r z i j =
      nullForm (2 * emitted p g * s / r^2) i j := by
  have h : HasDerivAt (mass b g p f) (-(emitted p g * s)) t :=
    (hf.const_mul (emitted p g)).const_sub (b+g)
  rw [field h hr hz, show -2 * -(emitted p g * s) = 2 * emitted p g * s by ring]

/-- An explicit differentiable pulse on the observation interval [0,1].
No assumptions about its extension beyond that interval are needed. -/
def profile (t : Real) := t^2 * (3-2*t)

theorem pulse_shape {t : Real} (lo : 0 <= t) (hi : t <= 1) :
    HasDerivAt profile (6*t*(1-t)) t /\ 0 <= 6*t*(1-t) /\
      0 <= profile t /\ profile t <= 1 := by
  have h := hasDerivAt_id' t
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . convert (h.fun_pow 2).fun_mul ((h.const_mul 2).const_sub 3) using 1
    norm_num
    ring
  . exact mul_nonneg (mul_nonneg (by norm_num) lo) (by linarith)
  . exact mul_nonneg (sq_nonneg _) (by linarith)
  . have c := mul_nonneg (sq_nonneg (1-t)) (show 0 <= 1+2*t by linarith)
    unfold profile
    linarith

/-- All hidden weights produce literally the same entire exterior mass
history after an allowed change of background and gap. -/
theorem invisible (p : Prob) :
    Exists fun b : Real => Exists fun g : Real =>
      0 <= b /\ 1 <= g /\ g <= 2 /\
      forall f : Real -> Real, mass b g p f = (fun t => 3 - f t) := by
  have pos : 0 < 2-p.val := by linarith [p.property.2]
  let g := 2 / (2-p.val)
  have lo : 1 <= g := by unfold g; field_simp; linarith [p.property.1]
  have hi : g <= 2 := by unfold g; field_simp; linarith [p.property.2]
  refine Exists.intro (3-g) (Exists.intro g (And.intro (by linarith)
    (And.intro lo (And.intro hi ?_))))
  intro f
  funext t
  have one : emitted p g = 1 := by
    unfold emitted g
    field_simp
  rw [mass, one]
  ring

/-- A fixed-radius clock's squared proper rate per unit retarded time.
Compare clocks on the same outgoing null ray. -/
def rate (m r : Real) := -metric m r 0 time time

theorem clock_pair {m r s : Real} (hr : 0 < r) (hs : r < s) (hm : 2*m < r) :
    let q := rate m r / rate m s
    (1-q) / (2*(1/r-q/s)) = m := by
  have h : 0 < s := lt_trans hr hs
  have b : 0 < rate m s := by
    simp only [rate, metric, neg_pos, sub_neg]
    field_simp
    linarith
  have a : 1/r - rate m r / rate m s / s =
      (s-r)/(r*s*rate m s) := by
    have eq : s * rate m s - r * rate m r = s-r := by
      unfold rate metric
      field_simp
      ring
    field_simp
    linarith
  have pos : 0 < 1/r - rate m r / rate m s / s := by
    rw [a]
    exact div_pos (by linarith) (mul_pos (mul_pos hr h) b)
  dsimp only
  rw [div_eq_iff (mul_pos (by norm_num) pos).ne']
  field_simp
  unfold rate metric
  field_simp
  ring

def ratio (m r s : Real) := rate m r / rate m s
def decode (q r s : Real) := (1-q) / (2*(1/r-q/s))

/-- No background calibration is needed with two epochs and a known
positive excitation scale. Both radii are outside the initial mass. -/
theorem two_epochs (p : Prob) (b : Real) {g r s : Real}
    (hg : 0 < g) (hr : 0 < r) (hs : r < s) (h : 2*(b+g) < r) :
    let read := fun t => ratio (mass b g p profile t) r s
    2 - 2*(decode (read 0) r s - decode (read 1) r s)/g = p.val := by
  have h0 : mass b g p profile 0 = b+g := by norm_num [mass, profile]
  have h1 : mass b g p profile 1 = b+g-emitted p g := by norm_num [mass, profile]
  have he := (bounds p hg).1
  dsimp only [decode, ratio]
  rw [h0, h1, clock_pair hr hs h, clock_pair hr hs (show 2*(b+g-emitted p g) < r by linarith)]
  unfold emitted
  field_simp
  ring

/-- An unknown offset may absorb all background mass. The bounded errors
here are in decoded mass, not raw clock readings. -/
theorem precision {I : Type} [Fintype I] (g : Real) (f : Real -> Real)
    (times : I -> Real) (err : I -> Real) (he : forall i, 0 <= err i)
    (radius : Real) (hr : 0 <= radius) :
    Within (fun (p : Prob) i => mass 0 g p f (times i)) Subtype.val err radius <->
    1 <= 2*radius \/ Good (fun i => g*f (times i)/2) err radius := by
  by_cases h : 1 <= 2*radius
  . refine iff_of_true (Exists.intro (fun _ => 1/2) ?_) (Or.inl h)
    intro p _ _
    exact abs_le.mpr (And.intro (by linarith [p.property]) (by linarith [p.property]))
  rw [or_iff_right h]
  apply finite_iff _ _ _ _ _ 1 he hr (lt_of_not_ge h)
  . intro d l a
    exact Exists.intro (Subtype.mk d (And.intro l a))
      (Exists.intro (Subtype.mk 0 (by norm_num)) (sub_zero d))
  intro p q i
  dsimp [mass, emitted]
  ring

/-- No finite collection of equally accurate intermediate samples beats
the endpoint pair under adversarial errors in the decoded masses. -/
theorem endpoints {I : Type} [Fintype I] {g e radius : Real}
    (hg : 0 < g) (he : 0 <= e) (hr : 0 <= radius)
    (f : Real -> Real) (times : I -> Real)
    (hf : forall i, 0 <= f (times i) /\ f (times i) <= 1)
    (i j : I) (a : f (times i) = 1) (b : f (times j) = 0) :
    Within (fun (p : Prob) k => mass 0 g p f (times k)) Subtype.val (fun _ => e) radius <->
    1 <= 2*radius \/ 4*e <= radius*g := by
  rw [precision g f times _ (fun _ => he) radius hr]
  apply or_congr Iff.rfl
  constructor
  . intro ok
    cases ok; rename_i k ok
    cases ok; rename_i l h
    have cap : g*f (times k)/2 - g*f (times l)/2 <= g/2 := by
      linarith [mul_le_mul_of_nonneg_left (hf k).2 hg.le, mul_nonneg hg.le (hf l).1]
    linarith [mul_le_mul_of_nonneg_left cap hr, h.2]
  . intro ok
    refine Exists.intro i (Exists.intro j ?_)
    dsimp only
    rw [a, b]
    constructor <;> linarith

/-- The entire history carries precisely two numbers for a known pulse
shape with distinct endpoint values. This includes all intermediate times. -/
theorem history_iff (b g B G : Real) (p q : Prob) :
    mass b g p profile = mass B G q profile <->
      b+g = B+G /\ emitted p g = emitted q G := by
  constructor
  . intro h
    have a := congrFun h 0
    have c := congrFun h 1
    norm_num [mass, profile] at a c
    exact And.intro a (by linarith)
  . intro h
    funext t
    rw [mass, mass, h.1, h.2]

/-- Even an estimator given the entire exact mass history has worst
case error at least one half when both nuisance parameters are free. -/
theorem uncalibrated (read : (Real -> Real) -> Real) (f : Real -> Real)
    {radius : Real} (ok : forall b g : Real, 0 <= b -> 1 <= g -> g <= 2 ->
      forall p : Prob, abs (p.val - read (mass b g p f)) <= radius) :
    1 <= 2*radius := by
  have same (p : Prob) : abs (p.val - read (fun t => 3 - f t)) <= radius := by
    cases invisible p; rename_i b h
    cases h; rename_i g h
    rw [<- h.2.2.2 f]
    exact ok b g h.1 h.2.1 h.2.2.1 p
  have a := abs_le.mp (same (Subtype.mk 0 (by norm_num)))
  have c := abs_le.mp (same (Subtype.mk 1 (by norm_num)))
  dsimp only at a c
  linarith

/-- Changing both background and gap is essential. If the background
is independently known, measuring the initial mass calibrates the gap. -/
theorem same_background {b g G : Real} {p q : Prob} (hg : 0 < g)
    (eq : mass b g p profile = mass b G q profile) : g = G /\ p = q := by
  have h := (history_iff b g b G p q).mp eq
  have e : g = G := by linarith [h.1]
  subst G
  refine And.intro rfl (Subtype.ext ?_)
  have m := h.2
  unfold emitted at m
  apply le_antisymm
  . apply le_of_mul_le_mul_left _ hg
    linarith
  . apply le_of_mul_le_mul_left _ hg
    linarith

/-- Exact finite change in the clock ratio. Two very close radii are
poorly conditioned away from a horizon. -/
theorem ratio_difference {m n r s : Real} (hr : 0 < r) (hs : r < s)
    (hm : 2*m < r) (hn : 2*n < r) :
    (ratio m r s - ratio n r s) * (r*s*rate m s*rate n s) = 2*(n-m)*(s-r) := by
  have h : 0 < s := lt_trans hr hs
  have pos (x : Real) (hx : 2*x < r) : 0 < rate x s := by
    simp only [rate, metric, neg_pos, sub_neg]
    field_simp
    linarith
  have hm' := pos m hm
  have hn' := pos n hn
  unfold ratio
  field_simp
  simp only [rate, metric]
  field_simp
  ring

/-- Raw squared-rate ratio error turned into mass error for any two
physically admissible masses. This is a bound on the feasible diameter. -/
theorem resolution {m n r s e : Real} (hr : 0 < r) (hs : r < s)
    (hm : 2*m < r) (hn : 2*n < r) (lm : 0 <= m) (ln : 0 <= n)
    (close : abs (ratio m r s - ratio n r s) <= e) :
    2*abs (n-m)*(s-r) <= e*(r*s) := by
  have h : 0 < s := lt_trans hr hs
  have bounds' (x : Real) (hx : 2*x < r) (lx : 0 <= x) :
      0 < rate x s /\ rate x s <= 1 := by
    simp only [rate, metric]
    constructor <;> field_simp <;> linarith
  have a := bounds' m hm lm
  have b := bounds' n hn ln
  have l := mul_pos hr h
  have cap : r*s*rate m s*rate n s <= r*s :=
    (mul_le_of_le_one_right (mul_pos l a.1).le b.2).trans (mul_le_of_le_one_right l.le a.2)
  have d := congrArg abs (ratio_difference hr hs hm hn)
  rw [abs_mul, abs_of_pos (mul_pos (mul_pos l a.1) b.1), abs_mul,
    abs_of_pos (sub_pos.mpr hs), abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)] at d
  rw [<- d]
  exact mul_le_mul close cap (mul_pos (mul_pos l a.1) b.1).le ((abs_nonneg _).trans close)

/-- For any interior time in the pulse, the radius-scaled curvature
measures the residual energy times the emission rate. -/
theorem luminosity (D : Fiber) (b g : Real) {r t z : Real}
    (hr : 0 < r) (hz : 0 < 1-z^2) (lo : 0 <= t) (hi : t <= 1) :
    r^2/2 * einstein (mass b g (parameter D) profile) t r z time time =
    (Redistribution.readout D exchange g g g -
      Matrix.trace (D.val * detector exchange false (level g))) * (6*t*(1-t)) := by
  rw [gate_budget, curvature _ _ _ (pulse_shape lo hi).1 hr hz, nullForm]
  field_simp

/-- A single measurement of the calibrated curvature at the peak
suffices if the energy scale and the pulse shape are known. -/
theorem peak (p : Prob) (b : Real) {g r z : Real}
    (hg : 0 < g) (hr : 0 < r) (hz : 0 < 1-z^2) :
    2 - 2*r^2 * einstein (mass b g p profile) (1/2) r z time time / (3*g) = p.val := by
  rw [curvature _ _ _ (pulse_shape (by norm_num : (0:Real) <= 1/2) (by norm_num)).1 hr hz,
    nullForm, emitted]
  field_simp
  ring

end Observer.Pulse
