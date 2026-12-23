import CoherenceCost
import EntropyRecovery
import BalanceData

/-! Quantitative consequences of the finite recovery results. -/
set_option autoImplicit false
noncomputable section
namespace Observer.CrossRecovery
open Translation DualReading ModularGap CoherenceCost Acceleration

/-- Visibility loss reduces the relative entropy of excitation against vacuum.
The vacuum is recovered exactly by the reference posterior. -/
theorem visibility_loss (v w : Prob) (h : v.val <= w.val) :
    2*((w.val-v.val)/4)^2 <=
      rel (view w true) (view w false) - rel (view v true) (view v false) := by
  cases (common_kernel w v 0).mp ((exact_iff w v).mpr h)
  rename_i K hk
  have map (s : Bool) : send (view w s) K = view v s :=
    Sufficiency.exact_law _ _ _ (hk s)
  have pos : forall i, 0 < (send (view w false) K).mass i := by
    rw [map]
    intro i
    norm_num [view]
  let g := pull (reverse (view w false) K pos) absent
  have bound (s : Bool) :
      2*(mean (view v s) g - mean (view w s) absent)^2 <=
        rel (view w s) (view w false) - rel (view v s) (view v false) := by
    have t := EntropyRecovery.posterior (view w s) (view w false) K pos
      (by intro i _; norm_num [view]) absent
    unfold g
    rw [<- map s, <- map false]
    exact t
  have vac : mean (view v false) g = mean (view w false) absent := by
    have z := bound false
    simp [rel] at z
    nlinarith [sq_nonneg (mean (view v false) g - mean (view w false) absent)]
  have gap : (w.val-v.val)/4 <= mean (view w true) absent - mean (view v true) g := by
    simp [mean,view,Fin.sum_univ_succ,absent,lo,hi] at vac
    simp [mean,view,Fin.sum_univ_succ,absent,lo,hi]
    linarith only [congrArg (fun z => (1-v.val)*z) vac,
      mul_nonneg (sub_nonneg.mpr v.property.2) (g 1).property.1,
      mul_le_of_le_one_right v.property.1 (g 0).property.2,
      mul_le_of_le_one_right (add_nonneg zero_le_one v.property.1) (g 2).property.2]
  have sq := mul_self_le_mul_self (by linarith : 0 <= (w.val-v.val)/4) gap
  linarith only [sq, bound true]

/-- The scalar observation model admits a matching pair for every
baseline in the interval, even when all intermediate settings are used. -/
theorem extremal_pair (a b d : Real) (hd : 0 <= d) :
    Exists fun x : Real => Exists fun y : Real =>
      x-y = d /\ forall c : Real, a <= c -> c <= b ->
        |(x+c)^2 - (y+c)^2| <= d*(b-a) := by
  refine Exists.intro ((d-a-b)/2) (Exists.intro ((-d-a-b)/2) (And.intro (by ring) ?_))
  intro c ha hb
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hd, mul_le_mul_of_nonneg_left hb hd]

open BalanceData Gravity Recovery

/-- Noise in normalized squared readings is amplified by the inverse
baseline separation. The guarantee holds everywhere in the component. -/
theorem shift_stability {P I C W : Type} [AddCommGroup W] [Module Real W]
    (T : P -> SymForm) (k : Real) (u : P -> Real)
    (grad : LinearMap (RingHom.id Real) (P -> Real) W)
    (part : P -> C) (a : I -> Setting P)
    (kernel : forall f, grad f = 0 <-> forall p q, part p = part q -> f p = f q)
    {R S : P -> SymForm} {r s : I -> Real}
    (hr : fits T k u grad a R r) (hs : fits T k u grad a S s)
    (p : P) (i j : I) (hi : active part a p i) (hj : active part a p j)
    (diff : Ne (baseline T k u (a i)) (baseline T k u (a j)))
    {e : Real}
    (di : |r i / weight (a i)^2 - s i / weight (a i)^2| <= e)
    (dj : |r j / weight (a j)^2 - s j / weight (a j)^2| <= e) :
    |inferred R T k p - inferred S T k p| *
      |baseline T k u (a i) - baseline T k u (a j)| <= e := by
  have eq : (inferred R T k p - inferred S T k p) *
      (baseline T k u (a i) - baseline T k u (a j)) =
      ((r i / weight (a i)^2 - s i / weight (a i)^2) -
       (r j / weight (a j)^2 - s j / weight (a j)^2))/2 := by
    rw [show inferred R T k p - inferred S T k p =
      (inferred R T k p - u p) - (inferred S T k p - u p) by ring,
      <- decode_shift T k u grad part a kernel hr p i j hi hj diff,
      <- decode_shift T k u grad part a kernel hs p i j hi hj diff]
    unfold decode
    have nz := sub_ne_zero.mpr diff
    rw [<- sub_div]
    field_simp
    ring
  rw [<- abs_mul,eq]
  have a1 := abs_le.mp di
  have a2 := abs_le.mp dj
  apply abs_le.mpr
  constructor <;> linarith

end Observer.CrossRecovery
