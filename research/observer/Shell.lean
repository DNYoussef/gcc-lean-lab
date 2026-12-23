import Pulse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Fixed areal radius, Minkowski inside, outgoing Vaidya outside.
Outward normal on both sides. Israel's surface law is an input.
Energy and pressure below include a factor of the shell area. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Shell
open Radiation Radiation.Axis Pulse
variable {r m x v z u : Real}

def energy (r x : Real) := r*(1-x)
def load (r x v : Real) := r*((1-x)^2/(4*x) - v/(2*x^3))

/-- Unit proper-time tangent (du/dtau = 1/x), outward unit conormal
dr/x and the angular first form. The inner side uses m = 0 and x = 1. -/
theorem first_form (hx : 0 < x) (h : x^2 = 1-2*m/r) (z : Real) :
    metric m r z time time / x^2 = -1 /\
    inverse m r z radial radial / x^2 = 1 /\
    metric m r z polar polar = metric 0 r z polar polar /\
    metric m r z azimuth azimuth = metric 0 r z azimuth azimuth := by
  simp only [metric, inverse, <- h, show 2*m/r-1 = -x^2 by linarith]
  constructor <;> simp [hx.ne']

/-- Mixed principal curvatures. At fixed radius the coordinate acceleration
has zero radial component. Only radial Christoffel symbols enter. -/
def kt (m r z v x : Real) := connection m r z v radial time time / x^3
def ka (m r z v x : Real) :=
  -connection m r z v radial polar polar / (x * metric m r z polar polar)

theorem angular (hr : 0 < r) (hx : 0 < x) (h : x^2 = 1-2*m/r)
    (hz : 0 < 1-z^2) (v : Real) :
    ka m r z v x = x/r /\
    -connection m r z v radial azimuth azimuth / (x * metric m r z azimuth azimuth) = x/r := by
  have e : r*x^2 = r-2*m := by rw [h]; field_simp
  simp only [ka, connection, metric]
  constructor <;> field_simp <;> linarith

/-- Area times the density and the tangential pressure from the
exterior-minus-interior jumps. Geometrized units, coupling 8 pi. -/
theorem junction (hr : 0 < r) (hx : 0 < x) (h : x^2 = 1-2*m/r)
    (hz : 0 < 1-z^2) (v : Real) :
    let a := ka m r z v x - ka 0 r z 0 1
    let t := kt m r z v x - kt 0 r z 0 1;
    -r^2*a = energy r x /\ r^2/2*(t+a) = load r x v := by
  have flat : (1 : Real)^2 = 1-2*0/r := by simp
  have e : m = r*(1-x^2)/2 := by rw [h]; field_simp; ring
  dsimp only
  rw [(angular hr hx h hz v).1, (angular hr (by norm_num) flat hz 0).1]
  simp only [kt, connection, energy, load, <- h]
  rw [e]
  constructor <;> field_simp <;> ring

theorem binding (hr : 0 < r) (h : x^2 = 1-2*m/r) :
    m = energy r x - energy r x ^ 2 / (2*r) := by
  have e : r*x^2 = r-2*m := by rw [h]; field_simp
  unfold energy
  field_simp
  linarith

/-- Retarded-time energy derivative. Convert once more to proper time
for comparison with the outward luminosity in the shell's frame. -/
theorem balance {M : Real -> Real} (hm : HasDerivAt M v u)
    (hr : 0 < r) (hz : 0 < 1-z^2) (hf : 0 < 1-2*M u/r) :
    let a := Real.sqrt (1-2*M u/r)
    HasDerivAt (fun t => energy r (Real.sqrt (1-2*M t/r))) (v/a) u /\
    v/a/a + r^2/2 * einstein M u r z time time / a^2 = 0 := by
  have hx := Real.sqrt_pos_of_pos hf
  dsimp only
  constructor
  . have d := (((hm.const_mul 2).div_const r).const_sub 1).sqrt hf.ne'
    convert (d.const_sub 1).const_mul r using 1
    field_simp
  . rw [field hm hr hz]
    simp only [nullForm]
    field_simp
    ring

/-- For outward emission the pressure is nonnegative. Its upper
dominant-energy bound gives an exact limit on the mass loss rate. -/
theorem dominant (hr : 0 < r) (hx : 0 < x) (hv : v <= 0) :
    abs (load r x v) <= energy r x <-> -2*v <= x^2*(1-x)*(5*x-1) := by
  have h : 0 <= load r x v := by
    apply mul_nonneg hr.le
    exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hv (by positivity)).trans
      (div_nonneg (sq_nonneg _) (by positivity)))
  rw [abs_of_nonneg h]
  unfold load energy
  apply Iff.trans (show r * _ <= r * _ <-> _ from mul_le_mul_iff_of_pos_left hr)
  field_simp
  constructor <;> intro e <;> linarith


/-- Local energy lost exceeds the Bondi loss for a bound shell.
The difference is the reduction in the magnitude of binding energy. -/
theorem loss {n y : Real} (hr : 0 < r) (a : x^2 = 1-2*m/r)
    (b : y^2 = 1-2*n/r) :
    m-n = (energy r x - energy r y)*((x+y)/2) := by
  rw [binding hr a, binding hr b]
  unfold energy
  field_simp
  ring

theorem extra {n y : Real} (hr : 0 < r) (a : x^2 = 1-2*m/r)
    (b : y^2 = 1-2*n/r) (lt : x < y) (cap : y <= 1) :
    m-n < energy r x - energy r y := by
  rw [loss hr a b]
  have h : 0 < energy r x - energy r y := by unfold energy; nlinarith
  exact mul_lt_of_lt_one_right h (by linarith)

def history (T u : Real) := 3 - profile (u/T)

/-- A lower bound on the pressure allowance over this particular
mass range. The first branch uses a cubic minorant, the second a
constant above the peak rate for duration eleven. -/
private theorem allowance (a s : Real) (low : 1/2 <= a) (hi : a <= 71/100)
    (hs : s <= 1) (sq : 4*a^2-1 = profile s) :
    12*s*(1-s) <= 11 * (a^2*(1-a)*(5*a-1)) := by
  by_cases small : a <= 5/8
  . have q : 0 <= 5*a^2 - 3*a/8 - 7/64 := by nlinarith [sq_nonneg (a-1/2)]
    have c : 0 <= -5*a^3 + 7*a^2/2 - (a+1/2)/8 := by
      linarith [mul_nonneg (sub_nonneg.mpr small) q]
    have m : 3/16 + 7/32 * profile s <= a^2*(1-a)*(5*a-1) := by
      rw [<- sq]
      linarith [mul_nonneg (sub_nonneg.mpr low) c]
    apply le_trans _ (mul_le_mul_of_nonneg_left m (by norm_num : (0:Real) <= 11))
    unfold profile
    -- Subtract 154*(1-s)*(s-3/8)^2 from the scaled cubic gap.
    -- The remainder is a positive quadratic with vertex 7899/22112.
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (s-3/8)),
      sq_nonneg (s-7899/22112)]
  have q : (18:Real)/25 <= (1-a)*(5*a-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr hi)]
  have m := mul_le_mul (show (25:Real)/64 <= a^2 by nlinarith) q
    (by norm_num) (sq_nonneg _)
  linarith [sq_nonneg (s-1/2)]

def pressureOK (T : Real) : Prop :=
  forall u : Real, 0 <= u -> u <= T ->
    let s := u/T
    let a := Real.sqrt (1-2*history T u/8)
    abs (load 8 a (-(6*s*(1-s)/T))) <= energy 8 a

/-- A concrete slow pulse is admissible throughout the interval. -/
theorem safe_pulse {T : Real} (ht : 11 <= T) (lo : 0 <= u) (hi : u <= T) :
    let s := u/T
    let a := Real.sqrt (1-2*history T u/8)
    let d := -(6*s*(1-s)/T)
    HasDerivAt (history T) d u /\ 1/2 <= a /\ a <= 3/4 /\
      abs (load 8 a d) <= energy 8 a := by
  have pos : 0 < T := by linarith
  have hs : u/T <= 1 := by field_simp; exact hi
  have h := pulse_shape (div_nonneg lo pos.le) hs
  let a := Real.sqrt (1-2*history T u/8)
  have sq : a^2 = 1-2*history T u/8 := Real.sq_sqrt (by unfold history; linarith [h.2.2.1])
  unfold history at sq
  have low : 1/2 <= a := by nlinarith [h.2.2.1,show 0 <= a from Real.sqrt_nonneg _]
  have high : a <= 71/100 := by nlinarith [h.2.2.2]
  refine And.intro ?_ (And.intro low (And.intro (by linarith : a <= 3/4) ?_))
  . convert (h.1.comp u ((hasDerivAt_id' u).div_const T)).const_sub 3 using 1
    ring
  . have c := allowance a _ low high hs (by linarith)
    apply (dominant (by norm_num : (0:Real)<8) (by linarith : 0 < a)
      (neg_nonpos.mpr (div_nonneg h.2.1 pos.le))).mpr
    have nn : 0 <= a^2*(1-a)*(5*a-1) := by linarith [h.2.1]
    rw [neg_mul_neg]
    rw [<- mul_div_assoc]
    apply le_of_mul_le_mul_right _ pos
    rw [show forall z : Real, z/T*T = z by intro z; field_simp]
    linarith [mul_le_mul_of_nonneg_right ht nn]

theorem eleven_suffices {T : Real} (ht : 11 <= T) : pressureOK T :=
  fun _ lo hi => (safe_pulse ht lo hi).2.2.2

theorem ten_fails {T : Real} (pos : 0 < T) (ht : T <= 10) : Not (pressureOK T) := by
  intro ok
  have test := ok (T/2) (by linarith) (by linarith)
  dsimp only at test
  have half : T/2/T = 1/2 := by field_simp
  unfold history at test
  rw [half] at test
  let a := Real.sqrt (1-2*(3-profile (1/2))/8)
  have sq : a^2 = 3/8 := by
    unfold a profile
    rw [Real.sq_sqrt] <;> norm_num
  have hx : 0 < a := by nlinarith [show 0 <= a from Real.sqrt_nonneg _]
  have lim := (dominant (by norm_num) hx (neg_nonpos.mpr (by positivity))).mp test
  rw [sq] at lim
  have rate : 3/10 <= -2 * (-(6*(1/2)*(1-1/2)/T)) := by field_simp; linarith
  have lt : a < 49/80 := by nlinarith
  nlinarith

/-- Exact minimum among positive integer durations in this model. -/
theorem whole_duration (n : Nat) (pos : 0 < n) :
    pressureOK n <-> 11 <= n := by
  constructor
  . intro ok
    by_contra bad
    have small : n <= 10 := by omega
    exact ten_fails (by exact_mod_cast pos) (by exact_mod_cast small) ok
  intro h
  exact eleven_suffices (by exact_mod_cast h)

theorem slow {T : Real} (ht : 32 <= T) (lo : 0 <= u) (hi : u <= T) :
    let s := u/T
    let a := Real.sqrt (1-2*history T u/8)
    let d := -(6*s*(1-s)/T)
    HasDerivAt (history T) d u /\ 1/2 <= a /\ a <= 3/4 /\
      abs (load 8 a d) <= energy 8 a := by
  exact safe_pulse (by linarith) lo hi

/-- At the original unit-duration midpoint even the pressure bound fails. -/
theorem fast_fails :
    let a := Real.sqrt (1-2*history 1 (1/2)/8)
    energy 8 a < abs (load 8 a (-(3/2))) := by
  let a := Real.sqrt (1-2*history 1 (1/2)/8)
  have e : a^2 = 3/8 := by
    unfold a history profile
    rw [Real.sq_sqrt] <;> norm_num
  have hx : 0 < a := by nlinarith [show 0 <= a from Real.sqrt_nonneg _]
  apply lt_of_not_ge
  intro h
  have b := (dominant (by norm_num) hx (by norm_num)).mp h
  rw [e] at b
  nlinarith

/-- Witness for every hidden mixture, at every stage f. Proper material
and apparatus each cost 1/4. The pointer keeps g*p/2. The remaining
unit of excitation runs down, with a quarter of each spent unit kept
as heat. A separate reserve funds heat and the redshift shortfall. -/
theorem inventory (p : DualReading.Prob) :
    Exists fun b : Real => Exists fun g : Real =>
    0 <= b /\ 1 <= g /\ g <= 2 /\ emitted p g = 1 /\
    (forall f : Real -> Real, mass b g p f = (fun t => 3-f t)) /\
    forall f y : Real, 0 <= f -> f <= 1 -> 0 < y -> y^2 = 1-2*(3-f)/8 ->
      let reserve := 4-1/2-g
      let draw := energy 8 (1/2) - energy 8 y - f + f/4
      0 <= draw /\ draw <= reserve /\
      energy 8 y = 1/4 + 1/4 + g*p.val/2 + (1-f) + f/4 + (reserve-draw) := by
  cases invisible p
  rename_i b hb
  cases hb
  rename_i g h
  have hist := h.2.2.2
  have zero := congrFun (hist (fun _ => 0)) 0
  have one := congrFun (hist (fun _ => 1)) 0
  simp only [mass] at zero one
  have e : emitted p g = 1 := by linarith
  refine Exists.intro b (Exists.intro g (And.intro h.1 (And.intro h.2.1
    (And.intro h.2.2.1 (And.intro e (And.intro hist ?_))))))
  intro f y lo hi pos eq
  have lower : 1/2 <= y := by nlinarith
  have upper : y <= 1 := by nlinarith
  have rest := binding (by norm_num) eq
  unfold emitted at e
  dsimp only [energy] at rest
  dsimp only [energy]
  refine And.intro ?_ (And.intro ?_ ?_)
  . nlinarith
  . nlinarith [h.2.2.1,sq_nonneg (8*(1-y))]
  . linarith

/-- As more of the pulse escapes, the reserve never recharges. -/
theorem draw_increases {f g y : Real} (a : x^2 = 1-2*(3-f)/8)
    (b : y^2 = 1-2*(3-g)/8) (hx : 0 < x) (hy : 0 < y) (cap : y <= 1)
    (lt : f < g) :
    energy 8 (1/2) - energy 8 x - f + f/4 <
    energy 8 (1/2) - energy 8 y - g + g/4 := by
  have xy : x < y := by nlinarith
  linarith [extra (by norm_num) a b xy cap]

end Observer.Shell
