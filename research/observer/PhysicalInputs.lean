import BallRule
import HeatBalance

/-! Which assumptions can be exchanged for observable restrictions?
The coordinate norm and the spacetime frame are still supplied. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.BallRule
open scoped ComplexOrder

/-- The full test domain need not be postulated. Demand that feasibility
depends only on squared radius, one unit test exists, the first coordinate
is capped at one, and equal mixtures are feasible. -/
structure Calibration (D : Real -> Real -> Real -> Prop) : Prop where
  unit : D 1 0 0
  cap : forall x y z, D x y z -> x <= 1
  radial : forall x y z a b c, x^2+y^2+z^2 = a^2+b^2+c^2 ->
    D x y z -> D a b c
  mid : forall x y z a b c, D x y z -> D a b c ->
    D ((x+a)/2) ((y+b)/2) ((z+c)/2)

theorem recover_ball {D : Real -> Real -> Real -> Prop} (h : Calibration D)
    (x y z : Real) : D x y z <-> ball x y z := by
  let r := Real.sqrt (x^2+y^2+z^2)
  have rr : r^2 = x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
  constructor
  . intro p
    have le := h.cap r 0 0 (h.radial x y z r 0 0 (by linarith) p)
    have pos : 0 <= r := Real.sqrt_nonneg _
    unfold ball
    nlinarith
  . intro p
    let s := Real.sqrt (1-r^2)
    have ss : s^2 = 1-r^2 := Real.sq_sqrt (by unfold ball at p; linarith)
    have a := h.radial 1 0 0 r s 0 (by linarith) h.unit
    have b := h.radial 1 0 0 r (-s) 0 (by linarith) h.unit
    exact h.radial _ _ _ x y z (by linarith) (h.mid _ _ _ _ _ _ a b)

theorem calibrated_born {D : Real -> Real -> Real -> Prop} (h : Calibration D)
    (p : Response) (fair : p 0 0 0 = 1/2)
    (pos : forall x y z, D x y z -> 0 <= p x y z)
    (mix : forall x y z a b c, D x y z -> D a b c ->
      p ((x+a)/2) ((y+b)/2) ((z+c)/2) = (p x y z + p a b c)/2) :
    Exists fun M : Qubit => M.PosSemidef /\ Matrix.trace M = 1 /\
      forall x y z, D x y z -> Matrix.trace (M * rho x y z) = (p x y z : Complex) := by
  have eq : D = ball := by funext x y z; exact propext (recover_ball h x y z)
  rw [eq] at pos mix
  rw [eq]
  exact born_qubit (p := p) {center := fair, nonneg := pos, mix := mix}

/-- Drop radial symmetry. A cube still has the calibrated axial cap,
the same unit test and midpoint closure. It admits an edge midpoint outside
the ball while excluding another point at the same radius. -/
def box (x y z : Real) := abs x <= 1 /\ abs y <= 1 /\ abs z <= 1

theorem anisotropic :
    box 1 0 0 /\ (forall x y z, box x y z -> x <= 1) /\
    (forall x y z a b c, box x y z -> box a b c ->
      box ((x+a)/2) ((y+b)/2) ((z+c)/2)) /\
    box 1 1 0 /\ Not (ball 1 1 0) /\ Not (Calibration box) := by
  refine And.intro (by norm_num [box]) (And.intro ?_ (And.intro ?_
    (And.intro (by norm_num [box]) (And.intro (by norm_num [ball]) ?_))))
  . intro x y z p
    exact le_trans (le_abs_self x) p.1
  . intro x y z a b c p q
    simp only [box,abs_le] at *
    refine And.intro (And.intro ?_ ?_) (And.intro (And.intro ?_ ?_) (And.intro ?_ ?_)) <;>
      linarith
  . intro h
    have k := (recover_ball h 1 1 0).mp (by norm_num [box])
    norm_num [ball] at k

end QuantumInfo.BallRule

namespace Observer.Gravity

/-- Candidate for the constant term, read from a local time axis
and the half trace. -/
def localTerm {P : Type} (R T : P -> SymForm) (k : Real) (p : P) :=
  halfTrace R p - ((R p).q 1 0 0 0 - k*(T p).q 1 0 0 0)

theorem constant_iff {P : Type} (R T : P -> SymForm) (k L : Real)
    (h : forall p, nine (balance (R p) (T p) k)) :
    Solves R T k L <-> forall p, localTerm R T k p = L := by
  constructor
  . intro sol p
    have q := sol p 1 0 0 0
    norm_num [metric] at q
    unfold localTerm
    linarith
  . intro same p t x y z
    have rays := (criterion (R p) (T p) k).mp (by
      simpa only [nine,rate_iff] using h p)
    apply Exists.elim rays
    intro c hc
    have clock := hc 1 0 0 0
    norm_num [metric] at clock
    have a := same p
    unfold localTerm at a
    have eq : L = halfTrace R p - c := by linarith
    rw [eq]
    linarith [hc t x y z]

def isotropic (a : Real) : SymForm :=
  {tt := a, xx := -a, yy := -a, zz := -a, tx := 0, ty := 0, tz := 0,
   xy := 0, xz := 0, yz := 0}

theorem invisible {P : Type} (f : P -> Real) :
    (forall p, nine (balance (isotropic (f p)) (isotropic 0) 1)) /\
    (forall L, Solves (fun p => isotropic (f p)) (fun _ => isotropic 0) 1 L <->
      forall p, f p = L) := by
  have h (p : P) : nine (balance (isotropic (f p)) (isotropic 0) 1) := by
    simp only [nine,rate_iff]
    norm_num [SymForm.q,isotropic]
    ring_nf
  refine And.intro h ?_
  intro L
  rw [constant_iff _ _ _ _ h]
  have eq (p : P) : localTerm (fun i => isotropic (f i))
      (fun _ => isotropic 0) 1 p = f p := by
    simp [localTerm,halfTrace,SymForm.q,isotropic]
    ring
  simp only [eq]

theorem two_sites :
    (forall p : Bool, nine (balance (isotropic (if p then 1 else 0)) (isotropic 0) 1)) /\
    Not (Exists fun L => Solves (fun p : Bool => isotropic (if p then 1 else 0))
      (fun _ => isotropic 0) 1 L) := by
  have h := invisible (fun p : Bool => if p then 1 else 0)
  refine And.intro h.1 ?_
  intro ex
  apply Exists.elim ex
  intro L sol
  have e := (h.2 L).mp sol
  have a := e true
  have b := e false
  norm_num at a b
  linarith

end Observer.Gravity
