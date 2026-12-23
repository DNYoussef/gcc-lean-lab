import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The distribution of an internal spacing

Fix two consecutive coordinates in a sorted sample of size n. For t in the
unit interval the gap is at least 1 - t exactly when subtracting 1 - t
from all later coordinates still leaves an ordered sample between 0 and t.
This translation preserves volume. Scaling all n coordinates accounts for
the factor t^n. The proof of `gap_cdf` compares volumes, so the value of
the constant density cancels.

Compare A. DasGupta, Finite Sample Theory of Order Statistics and Extremes,
Theorem 6.6(b), PDF p. 13, https://www.stat.purdue.edu/~dasgupta/orderstats.pdf
The joint simplex law in that theorem includes the left end spacing.
Here we need only the marginal of each internal spacing.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise

noncomputable section
namespace GapVolume
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : Nat}

/-- Nondecreasing real rows with every entry between zero and t, endpoints included. -/
def ordered (n : Nat) (t : Real) : Set (Fin n -> Real) :=
  {x | And (Monotone x) (forall i, And (0 <= x i) (x i <= t))}

/-- A nonnegative dilation gives the ordered region, including the collapse at zero. -/
theorem scale {t : Real} (ht : 0 <= t) :
    ordered n t = HSMul.hSMul t (ordered n 1) := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  case mp =>
    rintro h
    rcases ht.eq_or_lt with hz | hp
    case inl =>
      subst t
      have e : x = 0 := funext fun i => le_antisymm (h.2 i).2 (h.2 i).1
      subst x
      exact Exists.intro 0 (And.intro
        (And.intro (fun _ _ _ => le_rfl) (fun _ => And.intro le_rfl zero_le_one))
        (zero_smul _ _))
    case inr =>
      refine Exists.intro (fun i => x i / t) (And.intro (And.intro ?_ ?_) ?_)
      case _ => exact fun _ _ hle => div_le_div_of_nonneg_right (h.1 hle) ht
      case _ =>
        intro i
        exact And.intro (div_nonneg (h.2 i).1 ht) ((div_le_one hp).mpr (h.2 i).2)
      case _ => funext i; simp; field_simp
  case mpr =>
    intro h
    cases h with
    | intro y hy =>
      rw [Eq.symm hy.2]
      exact And.intro (fun _ _ hle => mul_le_mul_of_nonneg_left (hy.1.1 hle) ht)
        (fun i => And.intro (mul_nonneg ht (hy.1.2 i).1)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy.1.2 i).2 ht))

/-- Translate only the coordinates strictly after position i. -/
def offset (i : Fin n) (t : Real) (k : Fin n) : Real := if k <= i then 0 else t-1

/-- The shift removes the required minimum gap between consecutive indices i and j. -/
theorem shift {t : Real} (ht : t <= 1) (i j : Fin n) (adj : j.val = i.val + 1)
    (x : Fin n -> Real) :
    Iff (And (ordered n 1 x) (1 - (x j - x i) <= t))
      (ordered n t (x + offset i t)) := by
  have ij : Not (j <= i) := by omega
  unfold ordered
  constructor
  case mp =>
    intro h
    have m := h.1.1
    have r := h.1.2
    have gap := h.2
    constructor
    case left =>
      intro a b hab
      change x a + (if a <= i then 0 else t-1) <= x b + (if b <= i then 0 else t-1)
      by_cases ha : a <= i
      case pos =>
        by_cases hb : b <= i
        case pos => simpa [ha, hb] using m hab
        case neg =>
          simp only [if_pos ha, if_neg hb]
          linarith [m ha, m (show j <= b by omega)]
      case neg => simpa [ha, show Not (b <= i) by omega] using m hab
    case right =>
      intro a
      simp only [Pi.add_apply, offset]
      by_cases ha : a <= i
      case pos =>
        simp only [if_pos ha]
        constructor <;> linarith [(r a).1, (r j).2, m ha]
      case neg =>
        simp only [if_neg ha]
        constructor <;> linarith [(r a).2, (r i).1, m (show j <= a by omega)]
  case mpr =>
    intro h
    have mono (a b : Fin n) (hab : a <= b) :
        x a + (if a <= i then 0 else t-1) <= x b + (if b <= i then 0 else t-1) := h.1 hab
    refine And.intro (And.intro ?_ ?_) ?_
    case _ =>
      intro a b hab
      have g := mono a b hab
      split_ifs at g <;> first | omega | linarith
    case _ =>
      intro a
      have g := h.2 a
      simp only [Pi.add_apply, offset] at g
      split_ifs at g <;> constructor <;> linarith
    case _ =>
      have g := mono i j (by omega)
      simp only [if_pos le_rfl, if_neg ij] at g
      linarith

/-- The gap constraint retains a fraction t^n of the ordered region. -/
theorem gap_volume {t : Real} (ht : 0 <= t) (hu : t <= 1)
    (i j : Fin n) (adj : j.val = i.val + 1) :
    volume {x | And (ordered n 1 x) (1 - (x j - x i) <= t)} =
      ENNReal.ofReal (t ^ n) * volume (ordered n 1) := by
  have e : {x | And (ordered n 1 x) (1 - (x j - x i) <= t)} =
      Set.preimage (fun x => x + offset i t) (ordered n t) := by
    ext x
    exact shift hu i j adj x
  rw [e, measure_preimage_add_right, scale ht, addHaar_smul_of_nonneg volume ht,
    Module.finrank_fin_fun]

/-- The density is constant on the closed ordered simplex and zero off it.
    Its value cancels, so we need neither a factorial nor a no-ties lemma. -/
theorem gap_cdf {W : Type} [MeasurableSpace W] {mu : Measure W}
    [IsProbabilityMeasure mu] (x : W -> Fin n -> Real) (d : ENNReal)
    (law : forall S : Set (Fin n -> Real), MeasurableSet S ->
      mu {a | S (x a)} = d * volume {v | And (ordered n 1 v) (S v)})
    (i j : Fin n) (adj : j.val = i.val + 1)
    (t : Real) (ht : 0 <= t) (hu : t <= 1) :
    mu {a | 1 - (x a j - x a i) <= t} = ENNReal.ofReal (t ^ n) := by
  have norm : d * volume (ordered n 1) = 1 := by
    have h := law Set.univ MeasurableSet.univ
    change mu Set.univ = d * volume {v | And (ordered n 1 v) True} at h
    simpa using h.symm
  have h := law {v | 1 - (v j - v i) <= t}
    (measurableSet_le (measurable_const.sub ((measurable_pi_apply j).sub
      (measurable_pi_apply i))) measurable_const)
  change mu {a | 1 - (x a j - x a i) <= t} =
    d * volume {v | And (ordered n 1 v) (1 - (v j - v i) <= t)} at h
  rw [h, gap_volume ht hu i j adj, mul_left_comm, norm, mul_one]

end GapVolume
