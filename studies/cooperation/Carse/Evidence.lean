import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Binary evidence and finite-law decision transport. Entropies use natural logs.
   The finite Pinsker proof adapts observer/EntropyRecovery.lean (2026-12-19).
   The binary gain formulation follows fuller/Gain.lean. No empirical calibration
   or channel reconstruction is supplied: the compared laws must be justified. -/
set_option autoImplicit false
noncomputable section
namespace Carse.Evidence
open Real

def information (p x y : Real) :=
  binEntropy (p*x+(1-p)*y) - p*binEntropy x - (1-p)*binEntropy y

theorem information_positive {p x y : Real} (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 <= x) (hx1 : x <= 1) (hy : 0 <= y) (hy1 : y <= 1)
    (different : Ne x y) : 0 < information p x y := by
  have h := strictConcave_binEntropy.2 (And.intro hx hx1) (And.intro hy hy1)
    different hp (sub_pos.mpr hp1) (show p+(1-p)=1 by ring)
  simp only [smul_eq_mul] at h
  unfold information
  linarith

-- Interior prior is essential: a certain prior has no information to gain.
theorem uninformative_iff {p x y : Real} (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 <= x) (hx1 : x <= 1) (hy : 0 <= y) (hy1 : y <= 1) :
    information p x y = 0 <-> x = y := by
  constructor
  . intro zero
    by_contra ne
    exact (information_positive hp hp1 hx hx1 hy hy1 ne).ne' zero
  . intro same
    subst y
    unfold information
    rw [show p*x+(1-p)*x=x by ring]
    ring

def posterior (p x y : Real) := p*x/(p*x+(1-p)*y)
def chooseB (p : Real) := (1/2:Real) < p

-- Zero-one classification with a strict majority rule. Both report events
-- have positive mass; both posteriors change, but neither crosses the action cutoff.
theorem informative_fixed_decision :
    0 < information (1/10) (3/5) (2/5) /\
    posterior (1/10) (3/5) (2/5) = 1/7 /\
    posterior (1/10) (2/5) (3/5) = 2/29 /\
    Not (chooseB (1/10)) /\
    Not (chooseB (posterior (1/10) (3/5) (2/5))) /\
    Not (chooseB (posterior (1/10) (2/5) (3/5))) := by
  refine And.intro (information_positive (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
  norm_num [posterior, chooseB]

structure Law (X : Type) [Fintype X] where
  mass : X -> Real
  pos : forall x, 0 <= mass x
  total : Finset.univ.sum mass = 1

abbrev Test (X : Type) := X -> {v : Real // 0 <= v /\ v <= 1}
variable {X : Type} [Fintype X]
def mean (p : Law X) (f : Test X) := Finset.univ.sum (fun x => p.mass x * (f x).val)
def supported (p q : Law X) := forall x, 0 < p.mass x -> 0 < q.mass x
def kl (p q : Law X) := Finset.univ.sum (fun x => p.mass x * (log (p.mass x)-log (q.mass x)))

private theorem poly_pos (t : Real) : 0 < 1 + t + t^2/3 := by
  linarith [sq_nonneg (2*t+3)]

private theorem log_poly (t : Real) : t - t^2/6 <= log (1 + t + t^2/3) := by
  let g := fun x : Real => log (1 + x + x^2/3) - x + x^2/6
  have dg (x : Real) : HasDerivAt g (x^3 / (9 * (1 + x + x^2/3))) x := by
    have u := hasDerivAt_id' x
    have v := u.pow 2
    have a := poly_pos x
    have h := (((((u.const_add 1).add (v.div_const 3)).log a.ne').sub u).add
      (v.div_const 6))
    convert h using 1
    norm_num
    generalize hy : 1 + x + x^2/3 = y at *
    field_simp
    rw [<- hy]
    ring
  have diff : Differentiable Real g := fun x => (dg x).differentiableAt
  have h : g 0 <= g t := by
    rcases le_total 0 t with ht|ht
    . apply monotoneOn_of_deriv_nonneg (convex_Ici 0) diff.continuous.continuousOn
        diff.differentiableOn _ (Set.self_mem_Ici) ht ht
      intro x hx
      have hx' : 0 <= x := interior_subset hx
      rw [(dg x).deriv]
      exact div_nonneg (pow_nonneg hx' _) (mul_pos (by norm_num) (poly_pos x)).le
    . apply antitoneOn_of_deriv_nonpos (convex_Iic 0) diff.continuous.continuousOn
        diff.differentiableOn _ ht (Set.self_mem_Iic) ht
      intro x hx
      have hx' : x <= 0 := Set.mem_Iic.mp (interior_subset hx)
      rw [(dg x).deriv, pow_succ]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg _) hx') (mul_pos (by norm_num) (poly_pos x)).le
  norm_num [g] at h
  linarith

private theorem dual {p q : Real} (hp : 0 <= p) (hq : 0 <= q)
    (hs : 0 < p -> 0 < q) (t : Real) :
    (p-q)*t - (p+2*q)*t^2/6 <= q-p + p*(log p-log q) := by
  rcases hp.eq_or_lt with h|h
  . rw [<- h]
    linarith only [mul_nonneg hq (poly_pos t).le]
  have a := mul_pos (hs h) (poly_pos t)
  have b := log_le_sub_one_of_pos (div_pos a h)
  rw [log_div a.ne' h.ne', log_mul (hs h).ne' (poly_pos t).ne'] at b
  have c := mul_le_mul_of_nonneg_left b hp
  rw [mul_sub p (_ / _) 1, mul_div_assoc', mul_comm p (_ * _), mul_div_assoc, div_self h.ne'] at c
  linarith only [c, mul_le_mul_of_nonneg_left (log_poly t) hp]


-- Absolute continuity excludes Lean's totalized log-zero from masquerading
-- as finite relative entropy when the reconstructed law omits a possible outcome.
theorem pinsker (p q : Law X) (hs : supported p q) (f : Test X) :
    2 * (mean p f - mean q f)^2 <= kl p q := by
  let d := mean p f - mean q f
  have point (x : X) :
      4*d*(p.mass x*(f x).val - q.mass x*(f x).val) - 2*d*(p.mass x-q.mass x)
      - (p.mass x+2*q.mass x)*(4*d^2)/6 <=
      q.mass x-p.mass x + p.mass x*(log (p.mass x)-log (q.mass x)) := by
    have small : (4*d*((f x).val-1/2))^2 <= 4*d^2 := by
      rw [mul_pow]
      have h : ((f x).val-1/2)^2 <= 1/4 := by
        linarith [mul_nonneg (f x).property.1 (sub_nonneg.mpr (f x).property.2)]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (4*d))]
    have w : 0 <= p.mass x + 2*q.mass x := by linarith [p.pos x, q.pos x]
    linarith only [dual (p.pos x) (q.pos x) (hs x) (4*d*((f x).val-1/2)),
      mul_le_mul_of_nonneg_left small w]
  have k := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, <- Finset.mul_sum,
    <- Finset.sum_div, <- Finset.sum_mul, p.total, q.total] at k
  unfold kl mean
  dsimp [d, mean] at k
  linarith only [k]

-- q is the reconstructed law after translation, on the same outcome space.
theorem expectation_error (p q : Law X) (hs : supported p q)
    {e : Real} (he : 0 <= e) (budget : kl p q <= 2*e^2) (f : Test X) :
    abs (mean p f - mean q f) <= e := by
  have h := (pinsker p q hs f).trans budget
  exact (sq_le_sq.mp (le_of_mul_le_mul_left h (by norm_num))).trans_eq (abs_of_nonneg he)

-- If translation selects a instead of b, its original-law regret is at most
-- twice the expectation-error budget. Applies to every competing bounded action.
theorem decision_regret (p q : Law X) (hs : supported p q)
    {e : Real} (he : 0 <= e) (budget : kl p q <= 2*e^2)
    (a b : Test X) (selected : mean q b <= mean q a) :
    mean p b - mean p a <= 2*e := by
  have ha := abs_le.mp (expectation_error p q hs he budget a)
  have hb := abs_le.mp (expectation_error p q hs he budget b)
  linarith

-- A strictly larger original margin preserves the unique preferred action.
-- The strict inequality deliberately does not decide ties at the boundary.
theorem same_action (p q : Law X) (hs : supported p q)
    {e : Real} (he : 0 <= e) (budget : kl p q <= 2*e^2)
    (a b : Test X) (margin : 2*e < mean p b - mean p a) :
    mean q a < mean q b := by
  by_contra notBetter
  have h := decision_regret p q hs he budget a b (le_of_not_gt notBetter)
  linarith

end Carse.Evidence
end
