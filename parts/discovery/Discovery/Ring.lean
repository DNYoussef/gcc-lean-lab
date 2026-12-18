import Mathlib.Tactic.DeriveFintype
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Instantaneous squared coherence for four oscillators, zero intrinsic
frequencies in a rotating frame, equal coupling K on each cycle edge.
No assumption that the order parameter is nonzero after a pulse.

What is proved, in plain words. Four phase oscillators sit on a ring (site 1 is coupled to sites 2
and 4, site 2 to 1 and 3, and so on) with equal coupling K and zero intrinsic frequencies (as if
seen in a frame rotating at the common frequency): theta_i' = K (sin (theta_next - theta_i) + sin
(theta_previous - theta_i)). X and Y are the sums of the cosines and sines of the four phases, and Q
= (X^2 + Y^2)/16 is the squared modulus of the complex order parameter (1/4) sum exp(i theta_j).
* `slope_eq`: if the four phase functions satisfy the equations of motion at one instant s
  (`FlowAt`), then Q has derivative `slope` = (X X' + Y Y')/8 at s, with the derivatives X', Y'
  evaluated from the equations.
* `one_B`, `one_C`: closed forms of the slope after advancing site 1 alone by an angle u, from the
  alternating state B = (0, pi, 0, pi) and from the adjacent-pairs state C = (0, 0, pi, pi): they
  are K sin(u)^2/2 and K sin(u)^2/4.
* `readout_eq`: the slope of Q right after pulsing two adjacent sites by pi/2, for the three states
  A = (0, pi/2, pi, 3 pi/2), B, C and the two pulse positions (sites 1, 2 or sites 2, 3), equals the
  table `code`: A gives K/2 at both positions, B gives 0 at both, C gives K at the first position
  and 0 at the second. `Discovery.Pairs` uses this table.

Idea of the argument. Pointwise calculus: the derivative of a sum of cosines and sines by the sum
and chain rules, then the product rule on X^2 + Y^2. No integration of the flow and no uniqueness of
solutions is used. For the one-site formulas, expand the sines of phase differences and leave sin u
and cos u symbolic. For the two-site table, every phase is a multiple of pi/2. In both calculations
`ring` simplifies the remaining algebra.

Comparison with the literature. The model is the Kuramoto model on a network with adjacency matrix
A, theta_i' = omega_i + K sum_j A_ij sin (theta_j - theta_i), and the complex order parameter (1/N)
sum exp(i theta_j); [Rodrigues2016] present both in Section 2 (order parameter in Eq. (2), network
form with constant coupling in Eq. (12); only the first part of the text was read). Here A is the
four-cycle and omega = 0. The derivative formula and the three closed forms are direct computations;
we did not find them stated in the sources consulted, and no published proof was read.

References
[Rodrigues2016] F. A. Rodrigues, T. K. DM. Peron, P. Ji, J. Kurths, "The Kuramoto model in complex
  networks", Phys. Rep. 610 (2016) 1-98, arXiv:1511.07139. -/
noncomputable section
open Real
namespace Discovery.Ring

/-- The velocity of a site with phase a whose two ring neighbours have phases b and d: K (sin (b - a) +
sin (d - a)). -/
def vel (K a b d : ℝ) : ℝ := K * (sin (b-a) + sin (d-a))
/-- Sum of the cosines of the four phases: the real part of four times the order parameter. -/
def X (a b c d : ℝ) : ℝ := cos a + cos b + cos c + cos d
/-- Sum of the sines of the four phases: the imaginary part of four times the order parameter. -/
def Y (a b c d : ℝ) : ℝ := sin a + sin b + sin c + sin d
/-- The squared coherence (X^2 + Y^2)/16, the squared modulus of the order parameter. -/
def Q (a b c d : ℝ) : ℝ := (X a b c d ^ 2 + Y a b c d ^ 2) / 16

/-- The time derivative of X along the ring equations: the sum of -sin (phase) times the velocity of
that site, each site paired with its two neighbours in cyclic order. -/
def dX (K a b c d : ℝ) : ℝ :=
  -sin a * vel K a b d + -sin b * vel K b c a +
    -sin c * vel K c d b + -sin d * vel K d a c
/-- The time derivative of Y along the ring equations: the sum of cos (phase) times the velocity of that
site. -/
def dY (K a b c d : ℝ) : ℝ :=
  cos a * vel K a b d + cos b * vel K b c a +
    cos c * vel K c d b + cos d * vel K d a c

/-- The derivative of Q along the ring equations: (X dX + Y dY)/8, from Q = (X^2 + Y^2)/16. -/
def slope (K a b c d : ℝ) : ℝ :=
  (X a b c d * dX K a b c d + Y a b c d * dY K a b c d) / 8

/-- Pointwise equations of motion suffice. No integration or uniqueness hypothesis is used to compute
the derivative. Hypotheses at the single time s: each of the four phases a, b, c, d (functions of time)
has, at s, the derivative given by the ring velocity `vel` of its site. Nothing is assumed at other
times. -/
structure FlowAt (K : ℝ) (a b c d : ℝ → ℝ) (s : ℝ) : Prop where
  A : HasDerivAt a (vel K (a s) (b s) (d s)) s
  B : HasDerivAt b (vel K (b s) (c s) (a s)) s
  C : HasDerivAt c (vel K (c s) (d s) (b s)) s
  D : HasDerivAt d (vel K (d s) (a s) (c s)) s

/-- If the four phases satisfy the equations of motion at time s, then Q (t) = Q (a t) (b t) (c t) (d t)
has derivative `slope` at s. -/
theorem slope_eq {K s : ℝ} {a b c d : ℝ → ℝ} (f : FlowAt K a b c d s) :
    HasDerivAt (fun t => Q (a t) (b t) (c t) (d t))
      (slope K (a s) (b s) (c s) (d s)) s := by
  -- Differentiate each cosine by the chain rule, then add the four derivatives. A site with phase
  -- theta contributes -sin(theta) times its phase velocity.
  have dx : HasDerivAt (fun t => X (a t) (b t) (c t) (d t))
      (dX K (a s) (b s) (c s) (d s)) s :=
    ((f.A.cos.add f.B.cos).add f.C.cos).add f.D.cos
  -- Likewise Y' is the sum of cos (phase) times the phase derivative.
  have dy : HasDerivAt (fun t => Y (a t) (b t) (c t) (d t))
      (dY K (a s) (b s) (c s) (d s)) s :=
    ((f.A.sin.add f.B.sin).add f.C.sin).add f.D.sin
  -- Q = (X^2 + Y^2)/16, so Q' = (2 X X' + 2 Y Y')/16. `convert` leaves the identity between this
  -- and (X dX + Y dY)/8, which ring checks.
  unfold Q slope
  convert (((dx.pow 2).add (dy.pow 2)).div_const 16) using 1
  ring

/-- Advance site 1 by u from the alternating state (0, pi, 0, pi). The initial slope of Q is K
sin(u)^2/2. -/
theorem one_B (K u : ℝ) :
    slope K u π 0 π = K * sin u ^ 2 / 2 := by
  -- Substitute the phases (u, pi, 0, pi), expand sin (b - a) with sin_sub and evaluate sin and cos
  -- at 0 and pi. ring then checks that the remaining expression in sin u and cos u equals K
  -- sin(u)^2/2; the cos u terms cancel.
  simp only [slope,X,Y,dX,dY,vel,sin_sub,sin_pi,cos_pi,sin_zero,cos_zero]
  ring

/-- Advance site 1 by u from the adjacent-pairs state (0, 0, pi, pi). The initial slope is K sin(u)^2/4,
half the slope from the alternating state. -/
theorem one_C (K u : ℝ) :
    slope K u 0 π π = K * sin u ^ 2 / 4 := by
  -- For the phases (u, 0, pi, pi) the velocities are 0, K sin u, 0 and -K sin u. So X' = 0 and Y' =
  -- 2 K sin u. Since Y = sin u, the slope is Y Y'/8 = K sin(u)^2/4.
  simp only [slope,X,Y,dX,dY,vel,sin_sub,sin_pi,cos_pi,sin_zero,cos_zero]
  ring

/-- The three candidate configurations of the four phases, before the pulse: A the quarter turn (0,
pi/2, pi, 3 pi/2), B the alternating state (0, pi, 0, pi), C the adjacent pairs (0, 0, pi, pi). -/
inductive State | A | B | C
  deriving DecidableEq, Fintype
open State

/-- Measure the initial slope of Q after advancing two adjacent sites by pi/2 on a fresh copy of the
state. Position false advances sites 1 and 2, and position true advances sites 2 and 3. -/
def readout (K : ℝ) : State → Bool → ℝ
  | A, false => slope K (π/2) (π/2+π/2) π (π+π/2)
  | A, true  => slope K 0 (π/2+π/2) (π+π/2) (π+π/2)
  | B, false => slope K (π/2) (π+π/2) 0 π
  | B, true  => slope K 0 (π+π/2) (π/2) π
  | C, false => slope K (π/2) (π/2) π π
  | C, true  => slope K 0 (π/2) (π+π/2) π

/-- The closed form of the readout: A gives K/2 at both positions, B gives 0 at both, C gives K at false
and 0 at true. -/
def code (K : ℝ) : State → Bool → ℝ
  | A, _     => K/2
  | B, _     => 0
  | C, false => K
  | C, true  => 0

/-- The slope of Q after the pulse equals the table `code` for every state and both pulse positions. -/
theorem readout_eq (K : ℝ) (a : State) (w : Bool) : readout K a w = code K a w := by
  -- Six cases (three states, two positions). In each, expand `slope` with the sine and cosine
  -- values at multiples of pi/2 and pi, then ring checks the arithmetic against the table entry.
  cases a <;> cases w <;>
    simp only [readout,code,slope,X,Y,dX,dY,vel,sin_sub,sin_add,cos_add,
      sin_pi,cos_pi,sin_zero,cos_zero,sin_pi_div_two,cos_pi_div_two] <;> ring
end Discovery.Ring
