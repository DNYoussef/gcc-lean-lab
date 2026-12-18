import Discovery.Ring
import Mathlib.Tactic.LinearCombination

/-! Second derivative of the squared coherence of four oscillators on a cycle, and its value in
three symmetric states after a one-site advance. File companion to `Discovery.Ring`, which treats
the first derivative.

What is proved, in plain words. Four phase oscillators with angles a, b, c, d sit on a 4-cycle
(a-b-c-d-a). Each one moves with velocity K (sin(left neighbour - self) + sin(right neighbour -
self)) (`Discovery.Ring.vel`). Let X and Y be the sums of the cosines and of the sines of the four
angles, and Q = (X^2 + Y^2)/16, the squared Kuramoto order parameter r^2, where r e^{i psi} is the
mean of the e^{i theta_j} ([WikiKuramoto2026], section "Transformation"). `Discovery.Ring` gives
the first derivative `slope` of Q along a solution. Here:
* `curvature_eq`, `second_derivative`: `curvature_eq` uses the equations of motion at a single
  time s (`FlowAt`) to differentiate `slope`, with the explicit result `curvature`.
  `second_derivative` assumes those equations on a neighbourhood of s. This makes `slope` equal
  to the actual first derivative of Q there, so the two functions have the same derivative at s,
  and the actual second derivative of Q at s equals `curvature`. Neither proof uses an existence
  or uniqueness theorem for solutions.
* `Jet`, `jet`: the triple (value, first derivative, second derivative) of Q at an angle
  configuration.
* `pulse_eq`: start from one of three states of the cycle, A = (0, pi/2, pi, 3pi/2) (a twisted
  state), B = (0, pi, 0, pi) (alternating), C = (0, 0, pi, pi) (adjacent pairs), advance the first
  site by an arbitrary angle u, and read the jet. With x = cos u the jets are the closed forms of
  `model`, for every coupling K. For example the value is (1-x)/8 in every state.

Idea of the argument. The second derivative is the derivative of (X dX + Y dY)/8, which is
(dX^2 + X ddX + dY^2 + Y ddY)/8 by the product rule. The derivative of dX = sum of -sin(angle) x
velocity is the sum of -cos(angle) velocity^2 - sin(angle) acceleration (`xx`), and similarly for
dY (`yy`); the acceleration of an oscillator is the derivative of `vel` (`acc`). `pulse_eq` is then
a finite calculation: substitute the angles (multiples of pi/2 and u), expand with the sine and
cosine addition formulas, and finish each of the nine identities (three states times value, slope,
curvature) with `ring` or `linear_combination` (eight of them use sin^2 u + cos^2 u = 1).

Comparison with the literature. The order parameter r is standard ([WikiKuramoto2026], same
section), and the file works with its square Q = r^2. We did not find a published statement or
proof of the four-cycle formula for the second time derivative of r^2, or of the three pulse
jets, in the sources consulted (the Wikipedia passage gives only the order parameter). No route
comparison is made.

References
[WikiKuramoto2026] Wikipedia contributors, "Kuramoto model", Wikipedia, page read in 2026. -/
noncomputable section
open Real Filter Topology
namespace Discovery.Ring

/-- The acceleration of the first oscillator: the derivative of `vel` along the flow, written in
terms of its own angle a, its two neighbours b and d, and the three velocities va, vb, vd.
Chain rule: d/dt sin(b - a) = cos(b - a) (vb - va), and likewise for d. -/
def acc (K a b d va vb vd : ℝ) : ℝ :=
  K*(cos (b-a)*(vb-va) + cos (d-a)*(vd-va))

/-- Time derivative of -sin(angle) times velocity, for an angle a with velocity v and acceleration
w: -cos(a) v^2 - sin(a) w. These are the terms of the derivative of dX. -/
def xx (a v w : ℝ) : ℝ := -(cos a * v) * v + -sin a * w
/-- Time derivative of cos(angle) times velocity: -sin(a) v^2 + cos(a) w. These are the terms of
the derivative of dY. -/
def yy (a v w : ℝ) : ℝ := -sin a * v * v + cos a * w

/-- Sum of a per-oscillator term g(angle, velocity, acceleration) over the four oscillators of
the cycle, each with its two neighbours (a with b and d, b with c and a, and so on). -/
def dd (g : ℝ → ℝ → ℝ → ℝ) (K a b c d : ℝ) : ℝ :=
  let r := vel K a b d
  let s := vel K b c a
  let t := vel K c d b
  let u := vel K d a c
  g a r (acc K a b d r s u) + g b s (acc K b c a s t r) +
    g c t (acc K c d b t u s) + g d u (acc K d a c u r t)

/-- The expression for the second time derivative of Q along the cycle dynamics, as a function of
the four angles: the product rule applied to `slope` = (X dX + Y dY)/8 gives
(dX^2 + X ddX + dY^2 + Y ddY)/8. -/
def curvature (K a b c d : ℝ) : ℝ :=
  (dX K a b c d * dX K a b c d + X a b c d * dd xx K a b c d +
   (dY K a b c d * dY K a b c d + Y a b c d * dd yy K a b c d)) / 8

variable {a b c d : ℝ → ℝ} {s K : ℝ}

/-- If the angles of a site and its two neighbours have derivatives r, t, u at time s, then
`vel` along the trajectory has derivative `acc`. The chain rule differentiates the two sine terms,
giving K times the sum of cos(b - a) (t - r) and cos(d - a) (u - r), at the angles at time s. -/
private theorem accel {r t u : ℝ} (K : ℝ)
    (f : HasDerivAt a r s) (g : HasDerivAt b t s) (h : HasDerivAt d u s) :
    HasDerivAt (fun x => vel K (a x) (b x) (d x))
      (acc K (a s) (b s) (d s) r t u) s :=
  (((g.sub f).sin).add (h.sub f).sin).const_mul K

/-- At a time s where the equations of motion hold (`FlowAt`), the derivative of `slope` along
the trajectory is `curvature`. Product rule on X dX + Y dY, with the derivatives of X, Y, dX, dY
obtained from the chain rule for cos and sin and the derivative of `vel` (`accel`). -/
theorem curvature_eq (f : FlowAt K a b c d s) :
    HasDerivAt (fun t => slope K (a t) (b t) (c t) (d t))
      (curvature K (a s) (b s) (c s) (d s)) s := by
  -- X and Y sum the four cosines and sines; differentiating each term brings in its oscillator's
  -- velocity and gives dX and dY.
  have dx : HasDerivAt (fun t => X (a t) (b t) (c t) (d t))
      (dX K (a s) (b s) (c s) (d s)) s :=
    ((f.A.cos.add f.B.cos).add f.C.cos).add f.D.cos
  have dy : HasDerivAt (fun t => Y (a t) (b t) (c t) (d t))
      (dY K (a s) (b s) (c s) (d s)) s :=
    ((f.A.sin.add f.B.sin).add f.C.sin).add f.D.sin
  -- Differentiate each of the four prescribed velocity functions along the trajectory at s.
  have ra := accel K f.A f.B f.D
  have rb := accel K f.B f.C f.A
  have rc := accel K f.C f.D f.B
  have rd := accel K f.D f.A f.C
  -- dX = sum of (-sin angle) x velocity: product rule on each term gives `dd xx`.
  have ddx : HasDerivAt (fun t => dX K (a t) (b t) (c t) (d t))
      (dd xx K (a s) (b s) (c s) (d s)) s :=
    ((((f.A.sin.neg.mul ra).add (f.B.sin.neg.mul rb)).add
      (f.C.sin.neg.mul rc)).add (f.D.sin.neg.mul rd))
  -- dY = sum of (cos angle) x velocity: likewise gives `dd yy`.
  have ddy : HasDerivAt (fun t => dY K (a t) (b t) (c t) (d t))
      (dd yy K (a s) (b s) (c s) (d s)) s :=
    ((((f.A.cos.mul ra).add (f.B.cos.mul rb)).add
      (f.C.cos.mul rc)).add (f.D.cos.mul rd))
  -- slope = (X dX + Y dY)/8: product rule twice, then divide by the constant 8.
  exact ((dx.mul ddx).add (dy.mul ddy)).div_const 8

/-- A solution on any neighborhood of s has this actual second derivative. The function
t |-> deriv Q at t equals `slope` for all t near s (`slope_eq`), and the derivative of `slope` at s
is `curvature` (`curvature_eq`, using only the equations of motion at s). -/
theorem second_derivative (f : ∀ᶠ r in 𝓝 s, FlowAt K a b c d r) :
    HasDerivAt (deriv (fun t => Q (a t) (b t) (c t) (d t)))
      (curvature K (a s) (b s) (c s) (d s)) s :=
  (curvature_eq f.self_of_nhds).congr_of_eventuallyEq
    (f.mono fun _ h => (slope_eq h).deriv)

/-- The measured jet contains value, slope and second derivative. -/
@[ext] structure Jet where
  val : ℝ
  first : ℝ
  second : ℝ

/-- The jet at the angle configuration (a, b, c, d) with coupling K: the value of Q and the two
formulas `slope` and `curvature` for its first and second time derivatives along the cycle
dynamics (justified along a local solution by `slope_eq` and `second_derivative`). -/
def jet (K a b c d : ℝ) : Jet :=
  ⟨Q a b c d,slope K a b c d,curvature K a b c d⟩

open State

/-- The jet after advancing the first site to the angle u in state A, B or C. A is the twisted
state (u, pi/2, pi, 3pi/2), B the alternating state (u, pi, 0, pi), and C the adjacent-pairs state
(u, 0, pi, pi). -/
def pulse (K u : ℝ) : State → Jet
  | A => jet K u (π/2) π (π+π/2)
  | B => jet K u π 0 π
  | C => jet K u 0 π π

/-- The closed forms of the three jets, as polynomials in K and x = cos u. In every state the
value is (1 - x)/8. -/
def model (K x : ℝ) : State → Jet
  | A => ⟨(1-x)/8, K*(1-x)^2/4, K^2*(1-x)^2*(x+3)/4⟩
  | B => ⟨(1-x)/8, K*(1-x)*(1+x)/2, K^2*(1-x)*(1+x)*(13*x+3)/4⟩
  | C => ⟨(1-x)/8, K*(1-x)*(1+x)/4, K^2*(1-x)*(1+x)*(x+3)/4⟩

set_option maxHeartbeats 1600000 in
/-- General angle, arbitrary common coupling. For every real coupling K and every angle u, the jet
after advancing the first site by u in state A, B or C is `model K (cos u)`. -/
theorem pulse_eq (K u : ℝ) (i : State) : pulse K u i = model K (cos u) i := by
  -- Split into the three states and the three components (value, slope, curvature), unfold
  -- every definition, and reduce the angles that are multiples of pi/2 with the addition
  -- formulas and the exact values of sine and cosine at 0, pi/2 and pi.
  cases i <;> ext <;>
    simp only [pulse,model,jet,Q,slope,curvature,X,Y,dX,dY,dd,xx,yy,acc,vel,
      sin_sub,cos_sub,sin_add,cos_add,sin_pi,cos_pi,sin_zero,cos_zero,
      sin_pi_div_two,cos_pi_div_two]
  -- Eight goals close after subtracting the indicated multiple of sin^2 u + cos^2 u - 1 from the
  -- difference of the two sides and normalizing the resulting polynomial (`linear_combination`).
  -- The twisted state's slope closes by polynomial normalization alone.
  -- State A, value.
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  -- State A, slope.
  · ring
  -- State A, curvature.
  · linear_combination K^2*(1-cos u)/4 * sin_sq_add_cos_sq u
  -- State B (alternating), value, slope, curvature.
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  · linear_combination K/2 * sin_sq_add_cos_sq u
  · linear_combination K^2*(13*cos u+3)/4 * sin_sq_add_cos_sq u
  -- State C (adjacent pairs), value, slope, curvature.
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  · linear_combination K/4 * sin_sq_add_cos_sq u
  · linear_combination K^2*(cos u+3)/4 * sin_sq_add_cos_sq u
end Discovery.Ring
