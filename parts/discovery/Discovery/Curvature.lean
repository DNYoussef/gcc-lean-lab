import Discovery.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Filter Topology
namespace Discovery.Ring

def acc (K a b d va vb vd : ℝ) : ℝ :=
  K*(cos (b-a)*(vb-va) + cos (d-a)*(vd-va))

def xx (a v w : ℝ) : ℝ := -(cos a * v) * v + -sin a * w
def yy (a v w : ℝ) : ℝ := -sin a * v * v + cos a * w

def dd (g : ℝ → ℝ → ℝ → ℝ) (K a b c d : ℝ) : ℝ :=
  let r := vel K a b d
  let s := vel K b c a
  let t := vel K c d b
  let u := vel K d a c
  g a r (acc K a b d r s u) + g b s (acc K b c a s t r) +
    g c t (acc K c d b t u s) + g d u (acc K d a c u r t)

def curvature (K a b c d : ℝ) : ℝ :=
  (dX K a b c d * dX K a b c d + X a b c d * dd xx K a b c d +
   (dY K a b c d * dY K a b c d + Y a b c d * dd yy K a b c d)) / 8

variable {a b c d : ℝ → ℝ} {s K : ℝ}

private theorem accel {r t u : ℝ} (K : ℝ)
    (f : HasDerivAt a r s) (g : HasDerivAt b t s) (h : HasDerivAt d u s) :
    HasDerivAt (fun x => vel K (a x) (b x) (d x))
      (acc K (a s) (b s) (d s) r t u) s :=
  (((g.sub f).sin).add (h.sub f).sin).const_mul K

theorem curvature_eq (f : FlowAt K a b c d s) :
    HasDerivAt (fun t => slope K (a t) (b t) (c t) (d t))
      (curvature K (a s) (b s) (c s) (d s)) s := by
  have dx : HasDerivAt (fun t => X (a t) (b t) (c t) (d t))
      (dX K (a s) (b s) (c s) (d s)) s :=
    ((f.A.cos.add f.B.cos).add f.C.cos).add f.D.cos
  have dy : HasDerivAt (fun t => Y (a t) (b t) (c t) (d t))
      (dY K (a s) (b s) (c s) (d s)) s :=
    ((f.A.sin.add f.B.sin).add f.C.sin).add f.D.sin
  have ra := accel K f.A f.B f.D
  have rb := accel K f.B f.C f.A
  have rc := accel K f.C f.D f.B
  have rd := accel K f.D f.A f.C
  have ddx : HasDerivAt (fun t => dX K (a t) (b t) (c t) (d t))
      (dd xx K (a s) (b s) (c s) (d s)) s :=
    ((((f.A.sin.neg.mul ra).add (f.B.sin.neg.mul rb)).add
      (f.C.sin.neg.mul rc)).add (f.D.sin.neg.mul rd))
  have ddy : HasDerivAt (fun t => dY K (a t) (b t) (c t) (d t))
      (dd yy K (a s) (b s) (c s) (d s)) s :=
    ((((f.A.cos.mul ra).add (f.B.cos.mul rb)).add
      (f.C.cos.mul rc)).add (f.D.cos.mul rd))
  exact ((dx.mul ddx).add (dy.mul ddy)).div_const 8

/-- A solution on any neighborhood of s has this actual second derivative. -/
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

def jet (K a b c d : ℝ) : Jet :=
  ⟨Q a b c d,slope K a b c d,curvature K a b c d⟩

open State

def pulse (K u : ℝ) : State → Jet
  | A => jet K u (π/2) π (π+π/2)
  | B => jet K u π 0 π
  | C => jet K u 0 π π

def model (K x : ℝ) : State → Jet
  | A => ⟨(1-x)/8, K*(1-x)^2/4, K^2*(1-x)^2*(x+3)/4⟩
  | B => ⟨(1-x)/8, K*(1-x)*(1+x)/2, K^2*(1-x)*(1+x)*(13*x+3)/4⟩
  | C => ⟨(1-x)/8, K*(1-x)*(1+x)/4, K^2*(1-x)*(1+x)*(x+3)/4⟩

set_option maxHeartbeats 1600000 in
/-- General angle, arbitrary common coupling. -/
theorem pulse_eq (K u : ℝ) (i : State) : pulse K u i = model K (cos u) i := by
  cases i <;> ext <;>
    simp only [pulse,model,jet,Q,slope,curvature,X,Y,dX,dY,dd,xx,yy,acc,vel,
      sin_sub,cos_sub,sin_add,cos_add,sin_pi,cos_pi,sin_zero,cos_zero,
      sin_pi_div_two,cos_pi_div_two]
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  · ring
  · linear_combination K^2*(1-cos u)/4 * sin_sq_add_cos_sq u
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  · linear_combination K/2 * sin_sq_add_cos_sq u
  · linear_combination K^2*(13*cos u+3)/4 * sin_sq_add_cos_sq u
  · linear_combination (1:ℝ)/16 * sin_sq_add_cos_sq u
  · linear_combination K/4 * sin_sq_add_cos_sq u
  · linear_combination K^2*(cos u+3)/4 * sin_sq_add_cos_sq u
end Discovery.Ring
