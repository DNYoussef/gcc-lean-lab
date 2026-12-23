import StateSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Basic

/-! Three calibrated coordinates. The ball and the meaning of a
fair mixture are assumptions. The probability functional and its
complex matrix representation follow; no dynamics are postulated. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.BallRule
open QuantumInfo.Born Matrix
open scoped ComplexOrder

def ball (x y z : Real) := x^2+y^2+z^2 <= 1
abbrev Response := Real -> Real -> Real -> Real

structure Rule (p : Response) : Prop where
  center : p 0 0 0 = 1/2
  nonneg : forall x y z, ball x y z -> 0 <= p x y z
  mix : forall x y z u v w, ball x y z -> ball u v w ->
    p ((x+u)/2) ((y+v)/2) ((z+w)/2) = (p x y z+p u v w)/2

def prob (a b c x y z : Real) := (1+a*x+b*y+c*z)/2

variable {p : Response}

theorem formula (h : Rule p) (x y z : Real) (d : ball x y z) :
    p x y z = prob (2*p 1 0 0-1) (2*p 0 1 0-1) (2*p 0 0 1-1) x y z := by
  have xy : Assignment (fun a b => p a b 0) := by
    refine { center := h.center, nonneg := ?_, mix := ?_ }
    . intro a b k
      exact h.nonneg _ _ _ (by simpa [ball,disk] using k)
    intro a b u v k l
    simpa using h.mix a b 0 u v 0 (by simpa [ball,disk] using k)
      (by simpa [ball,disk] using l)
  have xz : Assignment (fun a b => p a 0 b) := by
    refine { center := h.center, nonneg := ?_, mix := ?_ }
    . intro a b k
      exact h.nonneg _ _ _ (by simpa [ball,disk] using k)
    intro a b u v k l
    simpa using h.mix a 0 b u 0 v (by simpa [ball,disk] using k)
      (by simpa [ball,disk] using l)
  have k : disk x y := by unfold ball at d; unfold disk; linarith [sq_nonneg z]
  have l : disk 0 z := by unfold ball at d; unfold disk; nlinarith [sq_nonneg x,sq_nonneg y]
  have m := h.mix x y z 0 0 0 d (by norm_num [ball])
  have n := h.mix x y 0 0 0 z (by simpa [ball,disk] using k) (by simpa [ball,disk] using l)
  have a := affine _ xy _ _ k
  have b := affine _ xz _ _ l
  simp only [add_zero,zero_add,h.center] at m n
  unfold prob
  linarith only [m,n,a,b]

theorem valid (h : Rule p) : ball (2*p 1 0 0-1) (2*p 0 1 0-1) (2*p 0 0 1-1) := by
  let a := 2*p 1 0 0-1
  let b := 2*p 0 1 0-1
  let c := 2*p 0 0 1-1
  let t := 1+(a^2+b^2+c^2)
  have ht : 0 < t := by unfold t; positivity
  have d : ball (-2*a/t) (-2*b/t) (-2*c/t) := by
    unfold ball
    field_simp
    unfold t
    linarith only [sq_nonneg (1-(a^2+b^2+c^2))]
  have f := h.nonneg _ _ _ d
  rw [formula h _ _ _ d] at f
  change 0 <= (1+a*(-2*a/t)+b*(-2*b/t)+c*(-2*c/t))/2 at f
  field_simp at f
  unfold t at f
  change a^2+b^2+c^2 <= 1
  linarith

theorem allowed {a b c : Real} (h : ball a b c) : Rule (prob a b c) := by
  constructor
  . norm_num [prob]
  . intro x y z d
    unfold prob
    unfold ball at h d
    linarith only [h,d,sq_nonneg (a+x),sq_nonneg (b+y),sq_nonneg (c+z)]
  intro x y z u v w _ _
  unfold prob
  ring

abbrev Qubit := Matrix Bool Bool Complex

def rho (a b c : Real) : Qubit := Matrix.of fun i j =>
  if i = j then Complex.mk ((if i then 1-c else 1+c)/2) 0
  else Complex.mk (a/2) ((if i then b else -b)/2)

theorem density {a b c : Real} (h : ball a b c) :
    (rho a b c).PosSemidef /\ trace (rho a b c) = 1 := by
  let r := (1-(a^2+b^2+c^2))/4
  have hr : 0 <= r := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have eq : (rho a b c).conjTranspose * rho a b c + HSMul.hSMul r (1 : Qubit) =
      rho a b c := by
    ext i j
    apply Complex.ext
    all_goals cases i <;> cases j <;>
      simp [conjTranspose_apply,mul_apply,rho] <;> (try unfold r) <;> ring
  constructor
  . have ps := (posSemidef_conjTranspose_mul_self (rho a b c)).add
      ((PosSemidef.one : (1 : Qubit).PosSemidef).smul hr)
    rwa [eq] at ps
  apply Complex.ext <;> simp [trace,rho]
  ring

theorem trace_rule {a b c x y z : Real} :
    trace (rho a b c * rho x y z) = (prob a b c x y z : Complex) := by
  apply Complex.ext <;>
    simp [trace,mul_apply,rho,Complex.mul_re,Complex.mul_im,prob] <;> ring

/-- No background Hilbert-space measure enters the Rule hypotheses. -/
theorem born_qubit (h : Rule p) :
    Exists fun D : Qubit => D.PosSemidef /\ trace D = 1 /\
      forall x y z, ball x y z -> trace (D * rho x y z) = (p x y z : Complex) := by
  have k := density (valid h)
  refine Exists.intro _ (And.intro k.1 (And.intro k.2 ?_))
  intro x y z d
  rw [trace_rule,formula h x y z d]

/-- Three fixed axial probabilities suffice. -/
theorem three_axes {r : Response} (hp : Rule p) (hr : Rule r)
    (hx : p 1 0 0 = r 1 0 0) (hy : p 0 1 0 = r 0 1 0) (hz : p 0 0 1 = r 0 0 1) :
    forall x y z, ball x y z -> p x y z = r x y z := by
  intro x y z d
  rw [formula hp _ _ _ d,formula hr _ _ _ d,hx,hy,hz]

private def scan {n : Nat} (x y z : Fin n -> Real) :
    LinearMap (RingHom.id Real) (Fin 3 -> Real) (Fin n -> Real) where
  toFun a i := a 0*x i + a 1*y i + a 2*z i
  map_add' a b := by funext i; simp; ring
  map_smul' r a := by funext i; simp; ring

/-- Fewer than three fixed calibrated binary expectations do not suffice
for all mixed responses. A small multiple of any invisible perturbation
would be a legal competitor to the central response. -/
theorem minimum {n : Nat} (x y z : Fin n -> Real)
    (identifies : forall p r, Rule p -> Rule r ->
      (forall i, p (x i) (y i) (z i) = r (x i) (y i) (z i)) ->
      forall a b c, ball a b c -> p a b c = r a b c) :
    3 <= n := by
  have inj : Function.Injective (scan x y z) := by
    rw [<- LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v zero
    let t := 1 + ((v 0)^2+(v 1)^2+(v 2)^2)
    have ht : 0 < t := by unfold t; positivity
    have ok : ball (v 0/t) (v 1/t) (v 2/t) := by
      unfold ball
      field_simp
      unfold t
      linarith only [sq_nonneg ((v 0)^2+(v 1)^2+(v 2)^2),sq_nonneg (v 0),
        sq_nonneg (v 1),sq_nonneg (v 2)]
    have all := identifies _ _ (allowed ok) (allowed (by norm_num [ball] : ball 0 0 0))
      (by
        intro i
        have van : v 0*x i + v 1*y i + v 2*z i = 0 := congrFun zero i
        unfold prob
        field_simp
        linarith)
    have a := all 1 0 0 (by norm_num [ball])
    have b := all 0 1 0 (by norm_num [ball])
    have c := all 0 0 1 (by norm_num [ball])
    simp only [prob,mul_zero,mul_one,add_zero] at a b c
    field_simp at a b c
    funext i
    fin_cases i <;> simp only [Pi.zero_apply] <;> linarith!
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi] using dim

/-- The same exact distinctions as the third-axis state, even on
every subset of settings, do not suffice to infer the mixing law. -/
theorem same_distinctions :
    Exists fun r : Response =>
      (forall x y z, ball x y z -> 0 <= r x y z /\ r x y z + r (-x) (-y) (-z) = 1) /\
      (forall x y z u v w, r x y z = r u v w <->
        prob 0 0 1 x y z = prob 0 0 1 u v w) /\ Not (Rule r) := by
  refine Exists.intro (fun _ _ z => (1+z^3)/2) (And.intro ?_ (And.intro ?_ ?_))
  . intro x y z h
    unfold ball at h
    constructor
    . have l : 0 <= 1+z := by nlinarith [sq_nonneg x,sq_nonneg y]
      linarith only [mul_nonneg l (show 0 <= z^2-z+1 by nlinarith [sq_nonneg (z-1/2)])]
    ring
  . intro x y z u v w
    unfold prob
    constructor
    . intro eq
      have p : z^3 = w^3 := by linarith
      have e : z = w := (show Odd 3 from by decide).strictMono_pow.injective p
      rw [e]
      ring
    intro eq
    have e : z = w := by linarith
    rw [e]
  intro rule
  have bad := rule.mix 0 0 0 0 0 1 (by norm_num [ball]) (by norm_num [ball])
  norm_num at bad

/-- The largest squared probability difference across all calibrated
tests. For responses satisfying `Rule`, `metric_iff` computes the value
from three axial probabilities per response without locating a maximizing axis. -/
def best (p r : Response) (m : Real) : Prop :=
  (forall x y z, ball x y z -> (p x y z-r x y z)^2 <= m) /\
  Exists fun x => Exists fun y => Exists fun z =>
    ball x y z /\ (p x y z-r x y z)^2 = m

def distanceSq (p r : Response) :=
  (p 1 0 0-r 1 0 0)^2+(p 0 1 0-r 0 1 0)^2+(p 0 0 1-r 0 0 1)^2

private theorem maximum (a b c : Real) :
    Exists fun x => Exists fun y => Exists fun z =>
      ball x y z /\ (a*x+b*y+c*z)^2 = a^2+b^2+c^2 := by
  let t := Real.sqrt (a^2+b^2+c^2)
  have eq : t^2 = a^2+b^2+c^2 := Real.sq_sqrt (by positivity)
  by_cases zero : t = 0
  . refine Exists.intro 0 (Exists.intro 0 (Exists.intro 0
      (And.intro (by norm_num [ball]) ?_)))
    rw [<- eq,zero]
    ring
  refine Exists.intro (a/t) (Exists.intro (b/t) (Exists.intro (c/t) (And.intro ?_ ?_)))
  . unfold ball
    apply le_of_eq
    field_simp
    linarith
  have same : a*(a/t)+b*(b/t)+c*(c/t) = t := by field_simp; linarith
  rw [same,eq]

set_option maxHeartbeats 800000 in
theorem metric_iff {r : Response} (hp : Rule p) (hr : Rule r) (m : Real) :
    best p r m <-> m = distanceSq p r := by
  let a := p 1 0 0-r 1 0 0
  let b := p 0 1 0-r 0 1 0
  let c := p 0 0 1-r 0 0 1
  have diff (x y z : Real) (d : ball x y z) : p x y z-r x y z = a*x+b*y+c*z := by
    rw [formula hp _ _ _ d,formula hr _ _ _ d]
    unfold prob a b c
    ring
  have exactMax : best p r (distanceSq p r) := by
    constructor
    . intro x y z d
      rw [diff _ _ _ d]
      change _ <= a^2+b^2+c^2
      unfold ball at d
      have k := mul_nonneg (show 0 <= a^2+b^2+c^2 by positivity) (sub_nonneg.mpr d)
      linarith only [k,sq_nonneg (a*y-b*x),sq_nonneg (b*z-c*y),sq_nonneg (a*z-c*x)]
    apply Exists.elim (maximum a b c)
    intro x h
    apply Exists.elim h
    intro y k
    apply Exists.elim k
    intro z l
    refine Exists.intro x (Exists.intro y (Exists.intro z (And.intro l.1 ?_)))
    rw [diff _ _ _ l.1]
    exact l.2
  have unique {s t : Real} (l : best p r s) (k : best p r t) : s <= t := by
    apply Exists.elim l.2
    intro x h
    apply Exists.elim h
    intro y h
    apply Exists.elim h
    intro z h
    rw [<- h.2]
    exact k.1 _ _ _ h.1
  exact Iff.intro (fun h => le_antisymm (unique h exactMax) (unique exactMax h))
    (fun eq => by rw [eq]; exact exactMax)

/-- Polarize three experimental maxima about a reference state. The
result is a relative inner product, independent of any absolute frame. -/
theorem geometry {r o : Response} (hp : Rule p) (hr : Rule r) (ho : Rule o)
    {m n s : Real} (a : best p o m) (b : best r o n) (c : best p r s) :
    (m+n-s)/2 = (p 1 0 0-o 1 0 0)*(r 1 0 0-o 1 0 0) +
      (p 0 1 0-o 0 1 0)*(r 0 1 0-o 0 1 0) + (p 0 0 1-o 0 0 1)*(r 0 0 1-o 0 0 1) := by
  rw [(metric_iff hp ho _).mp a,(metric_iff hr ho _).mp b,(metric_iff hp hr _).mp c]
  unfold distanceSq
  ring

end QuantumInfo.BallRule
