import Direction
import Ordering
import MonotoneStep
import StepValues
import Decode

set_option autoImplicit false
namespace Progression
open StepValues
noncomputable section

-- Both charts advance W (the original state raised to r). The same signed
-- increment d advances W exactly. This step law is for real arithmetic.
def run (f : Real -> Real -> Real) (start d : Real) : Nat -> Real
  | 0 => start
  | i+1 => f (run f start d i) d

variable {W V d : Real}

theorem compareStep (hw : 0 < W) (low : -W < d) (hd : Ne d 0) :
    B W d < A W d := by
  have s := data hw low hd
  have ht : -1 < d / W := by
    have h := div_pos (show 0 < d+W by linarith) hw
    rw [add_div, div_self hw.ne'] at h
    linarith
  have h := DirectionOrdering.normalized_A_gt_B _ _ _ _ _ ht
    (div_ne_zero hd hw.ne') s.hx s.hy s.ha s.hb
  exact (div_lt_div_iff_of_pos_right hw).mp h

theorem forwardExact (hw : 0 < W) (hd : 0 < d) : A W d < W + d := by
  have s := data hw (by linarith : -W < d) hd.ne'
  have h := DirectionExact.forwardA (div_pos hd hw) s.hx s.ha
  rw [<- div_self hw.ne', <- add_div] at h
  exact (div_lt_div_iff_of_pos_right hw).mp h

theorem reverseExact (hw : 0 < W) (low : -W < d) (hd : d < 0) :
    W + d < B W d := by
  have s := data hw low hd.ne
  have ht : -1 < d / W := by
    have h := div_pos (show 0 < d+W by linarith) hw
    rw [add_div, div_self hw.ne'] at h
    linarith
  have h := DirectionExact.backwardB ht (div_neg_of_neg_of_pos hd hw) s.hy s.hb
  rw [<- div_self hw.ne', <- add_div] at h
  exact (div_lt_div_iff_of_pos_right hw).mp h

theorem forwardOrder (hw : 0 < W) (le : W <= V) (hd : 0 < d) :
    A W d <= A V d := by
  have hw' := data hw (by linarith : -W < d) hd.ne'
  have hv' := data (hw.trans_le le) (by linarith : -V < d) hd.ne'
  refine MonotoneStep.forward hw le hd hw'.xpos hv'.xpos ?_ ?_ ?_ ?_
  { rw [hw'.hx]; ring }
  { rw [hv'.hx]; ring }
  { rw [hw'.ha]; unfold DirectionOrdering.baseA; ring }
  { rw [hv'.ha]; unfold DirectionOrdering.baseA; ring }

theorem reverseOrder (hw : 0 < W) (le : W <= V) (low : -W < d) (hd : d < 0) :
    B W d <= B V d := by
  have hw' := data hw low hd.ne
  have hv' := data (hw.trans_le le) (by linarith : -V < d) hd.ne
  have hx : (y (d/W))^3 = 1 + 3*d/(8*W) := by rw [hw'.hy]; ring
  refine MonotoneStep.reverse hw le hd hw'.ypos hv'.ypos hx ?_
    (MonotoneStep.reverseBase hw low hx) ?_ ?_
  { rw [hv'.hy]; ring }
  { rw [hw'.hb]; unfold DirectionOrdering.baseB; ring }
  { rw [hv'.hb]; unfold DirectionOrdering.baseB; ring }

-- From a common start, the intermediate orders persist at every step.
-- Positivity in reverse only needs to be checked at the target.
def exactW (start d : Real) (n : Nat) := start + (n:Real) * d

theorem next (n : Nat) : exactW W d (n+1) = exactW W d n + d := by
  unfold exactW
  rw [Nat.cast_succ]
  ring

private theorem riseStep {u v e : Real} (hu : 0 < u) (uv : u <= v)
    (ve : v <= e) (hd : 0 < d) :
    0 < B u d /\ B u d < A v d /\ A v d < e+d := by
  have low : -u < d := by linarith
  exact And.intro (data hu low hd.ne').bpos (And.intro
    ((compareStep hu low hd.ne').trans_le (forwardOrder hu uv hd))
    ((forwardExact (hu.trans_le uv) hd).trans_le (by linarith)))

private theorem fallStep {u v e : Real} (he : 0 < e+d) (eu : e <= u)
    (uv : u <= v) (hd : d < 0) :
    e+d < B u d /\ B u d < A v d := by
  have hu : 0 < u := by linarith
  have low : -u < d := by linarith
  have hv : 0 < v := hu.trans_le uv
  refine And.intro ?_ ?_
  { exact lt_of_le_of_lt (by linarith : e+d <= u+d) (reverseExact hu low hd) }
  { exact lt_of_le_of_lt (reverseOrder hu uv low hd) (compareStep hv (by linarith) hd.ne) }

theorem increasing (hw : 0 < W) (hd : 0 < d) (n : Nat) :
    0 < run B W d (n+1) /\ run B W d (n+1) < run A W d (n+1) /\
    run A W d (n+1) < exactW W d (n+1) := by
  induction n with
  | zero =>
    rw [next, show exactW W d 0 = W by simp [exactW]]
    exact riseStep hw le_rfl le_rfl hd
  | succ i ih =>
    rw [next]
    exact riseStep ih.1 ih.2.1.le ih.2.2.le hd

theorem decreasing (hd : d < 0) (n : Nat) (he : 0 < exactW W d (n+1)) :
    exactW W d (n+1) < run B W d (n+1) /\ run B W d (n+1) < run A W d (n+1) := by
  induction n with
  | zero =>
    rw [next, show exactW W d 0 = W by simp [exactW]] at he
    rw [next, show exactW W d 0 = W by simp [exactW]]
    exact fallStep he le_rfl le_rfl hd
  | succ i ih =>
    rw [next] at he
    rw [next]
    have h := ih (by linarith)
    exact fallStep he h.1.le h.2.le hd

def err (v e r : Real) : Real := |v ^ (1/r) / e ^ (1/r) - 1|

theorem chooseA {r : Real} (hr : Ne r 0) (hw : 0 < W) (hd : 0 < d) (n : Nat) :
    err (run A W d (n+1)) (exactW W d (n+1)) r <
    err (run B W d (n+1)) (exactW W d (n+1)) r := by
  have h := increasing hw hd n
  have hm := h.1.trans h.2.1
  exact Decode.closer h.1 hm (hm.trans h.2.2) hr (Or.inl h.2)

theorem chooseB {r : Real} (hr : Ne r 0) (hd : d < 0) (n : Nat)
    (he : 0 < exactW W d (n+1)) :
    err (run B W d (n+1)) (exactW W d (n+1)) r <
    err (run A W d (n+1)) (exactW W d (n+1)) r := by
  have h := decreasing hd n he
  have hm := he.trans h.1
  exact Decode.closer (hm.trans h.2) hm he hr (Or.inr h)

#print axioms compareStep
#print axioms forwardExact
#print axioms reverseExact
#print axioms forwardOrder
#print axioms reverseOrder
#print axioms next
#print axioms increasing
#print axioms decreasing
#print axioms chooseA
#print axioms chooseB
end
end Progression
