import Discovery.Green

/-!
Two hubs joined by an edge of weight w each carry two unit-weight leaves.
For nonnegative w these weights represent cut capacities or passive conductances.
-/

namespace Discovery.Cuts

-- Number of selected leaves among two labelled leaves on one hub.
noncomputable def count (i j : Bool) : Real := (if i then 1 else 0) + (if j then 1 else 0)

theorem count_bounds (i j : Bool) : 0 <= count i j /\ count i j <= 2 := by
  cases i <;> cases j <;> norm_num [count]

-- Both hubs out, both in, only the left in, only the right in.
noncomputable def cut (w a b : Real) : Real :=
  min (min (a + b) (2 - a + (2 - b))) (min (2 - a + b + w) (a + (2 - b) + w))

theorem cut_value {w a b : Real} (hw : 2 <= w)
    (ha : 0 <= a /\ a <= 2) (hb : 0 <= b /\ b <= 2) :
    cut w a b = min (a + b) (4 - a - b) := by
  have h : min (a + b) (4 - a - b) <= 2 := by
    rcases le_total (a + b) 2 with hs | hs
    case inl => exact le_trans (min_le_left _ _) hs
    case inr => exact le_trans (min_le_right _ _) (by linarith)
  unfold cut
  rw [show 2 - a + (2 - b) = 4 - a - b by ring]
  exact min_eq_left (le_trans h (le_min (by linarith) (by linarith)))

noncomputable def profile (w : Real) (l1 l2 r1 r2 : Bool) : Real :=
  cut w (count l1 l2) (count r1 r2)

theorem same_profile {w u : Real} (hw : 2 <= w) (hu : 2 <= u) :
    profile w = profile u := by
  funext i j k l
  unfold profile
  rw [cut_value hw (count_bounds i j) (count_bounds k l),
      cut_value hu (count_bounds i j) (count_bounds k l)]

-- Outgoing currents at the four leaves and the two interior hubs.
def kcl (w l1 l2 r1 r2 x y : Real) : Prop :=
  l1 - x = 1 /\ l2 - x = 0 /\ r1 - y = -1 /\ r2 - y = 0 /\
  (x - l1) + (x - l2) + w * (x - y) = 0 /\
  (y - r1) + (y - r2) + w * (y - x) = 0

structure Potential where
  l1 : Real
  l2 : Real
  r1 : Real
  r2 : Real
  x : Real
  y : Real

def measured (w v : Real) : Prop :=
  Exists fun p : Potential => kcl w p.l1 p.l2 p.r1 p.r2 p.x p.y /\ p.l1 - p.r1 = v

theorem measured_iff {w v : Real} (hw : 0 < w) :
    measured w v <-> v = 2 + 1 / w := by
  constructor
  case mp =>
    intro hmeas
    cases hmeas with
    | intro p hp =>
      unfold kcl at hp
      have h : p.x - p.y = 1 / w := by
        apply (eq_div_iff (ne_of_gt hw)).mpr
        rw [mul_comm]
        linarith
      linarith
  case mpr =>
    rintro rfl
    have h : w * (1 / w) = 1 := mul_one_div_cancel (ne_of_gt hw)
    refine Exists.intro (Potential.mk (1 + 1 / w) (1 / w) (-1) 0 (1 / w) 0) ?_
    dsimp only
    unfold kcl
    refine And.intro ?_ (by ring)
    simp only [sub_zero, sub_self, zero_sub, mul_neg, h]
    ring_nf
    simp

theorem identifies {w u v : Real} (hw : 0 < w) (hu : 0 < u)
    (hwv : measured w v) (huv : measured u v) : w = u := by
  have h := add_left_cancel (((measured_iff hw).mp hwv).symm.trans ((measured_iff hu).mp huv))
  simpa only [one_div, inv_inj] using h

-- Selecting the left pair detects any bridge below the threshold.
theorem below_threshold {w : Real} (hw : w < 2) :
    profile w true true false false = w := by
  norm_num [profile, cut, count]
  exact hw.le

theorem example_pair :
    profile 3 = profile 4 /\ measured 3 (7 / 3) /\ measured 4 (9 / 4) /\
    Ne (7 / 3 : Real) (9 / 4) := by
  refine And.intro (same_profile (by norm_num) (by norm_num)) ?_
  rw [measured_iff (by norm_num : (0 : Real) < 3), measured_iff (by norm_num : (0 : Real) < 4)]
  norm_num

end Discovery.Cuts
