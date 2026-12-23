import Cuts

/-! Replace the hidden bridge in Cuts by a path x--z--y. Its two positive
conductances a,b are also its capacities. Only the four leaves are terminals. -/
set_option autoImplicit false
noncomputable section
namespace Discovery.Series
open Discovery.Cuts

-- With equal hub labels the middle vertex can agree or cut both links.
-- With opposite labels it cuts exactly one link. Minimize over both choices.
def profile (a b : Real) (i j k l : Bool) : Real :=
  let s := count i j
  let t := count k l
  min (min (s + t + min 0 (a+b)) (2-s + (2-t) + min 0 (a+b)))
    (min (2-s + t + min a b) (s + (2-t) + min a b))

variable {a b c d : Real}

theorem cut_reduction (ha : 0 < a) (hb : 0 < b) :
    profile a b = Cuts.profile (min a b) := by
  funext i j k l
  simp only [profile, min_eq_left (add_pos ha hb).le, add_zero, Cuts.profile, cut]

theorem clipped (w : Real) : Cuts.profile w = Cuts.profile (min 2 w) := by
  rcases le_total 2 w with h | h
  case inl => rw [min_eq_left h]; exact same_profile h le_rfl
  case inr => rw [min_eq_right h]

theorem cuts_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    profile a b = profile c d <-> min 2 (min a b) = min 2 (min c d) := by
  rw [cut_reduction ha hb, cut_reduction hc hd]
  constructor
  case mp =>
    intro h
    have point (w : Real) : Cuts.profile w true true false false = min 2 w := by
      rcases lt_or_ge w 2 with hw | hw
      case inl => rw [below_threshold hw, min_eq_right hw.le]
      case inr =>
        rw [same_profile hw (le_refl 2)]
        norm_num [Cuts.profile, cut, count, min_eq_left hw]
    rw [<- point, <- point, h]
  case mpr =>
    intro h
    rw [clipped (min a b), clipped (min c d), h]

structure Ports where
  l1 : Real
  l2 : Real
  r1 : Real
  r2 : Real

def total (a b : Real) : Real := 1/a + 1/b

-- Ohm's law in resistance form, then conservation at the three hidden nodes.
-- j,k flow left to right. The sensor reads x-z, independent of voltage gauge.
def sensed (a b : Real) (i v : Ports) (drop : Real) : Prop :=
  exists x y z j k : Real,
    v.l1 - x = i.l1 /\ v.l2 - x = i.l2 /\ v.r1 - y = i.r1 /\ v.r2 - y = i.r2 /\
    x-z = (1/a)*j /\ z-y = (1/b)*k /\
    (x-v.l1) + (x-v.l2) + j = 0 /\ k-j = 0 /\ (y-v.r1) + (y-v.r2) - k = 0 /\
    x-z = drop

def boundary (a b : Real) (i v : Ports) : Prop := exists drop, sensed a b i v drop

def reduced (r : Real) (i v : Ports) : Prop :=
  let x := v.l1-i.l1
  let y := v.r1-i.r1
  v.l2-x = i.l2 /\ v.r2-y = i.r2 /\
  i.l1+i.l2 + (i.r1+i.r2) = 0 /\ x-y = r*(i.l1+i.l2)

theorem elimination (i v : Ports) (drop : Real) :
    sensed a b i v drop <-> reduced (total a b) i v /\ drop = (1/a)*(i.l1+i.l2) := by
  unfold reduced total
  dsimp only
  constructor
  case mp =>
    intro h
    unfold sensed at h
    casesm* Exists _, _ /\ _
    rename_i x y z j k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have hj : j = i.l1+i.l2 := by linarith
    have hk : k = i.l1+i.l2 := by linarith
    rw [hj] at h5
    rw [hk] at h6
    rw [add_mul]
    and_intros <;> linarith
  case mpr =>
    intro h
    have hv := h.1.2.2.2
    rw [add_mul] at hv
    unfold sensed
    use v.l1-i.l1, v.r1-i.r1, v.l1-i.l1-drop, i.l1+i.l2, i.l1+i.l2
    and_intros <;> linarith

theorem response (i v : Ports) :
    boundary a b i v <-> reduced (total a b) i v := by
  simp only [boundary, elimination, exists_and_left, exists_eq, and_true]

def drive := Ports.mk 1 0 (-1) 0
def probe (r : Real) := Ports.mk (1+r) r (-1) 0

theorem probe_iff (r : Real) : boundary a b drive (probe r) <-> r = total a b := by
  rw [response]
  simp [drive, probe, reduced]

theorem boundary_iff : boundary a b = boundary c d <-> total a b = total c d := by
  constructor
  case mp =>
    intro h
    apply (probe_iff _).mp
    rw [<- h, probe_iff]
  case mpr =>
    intro h
    funext i v
    exact propext (by rw [response, response, h])

theorem joint_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (profile a b = profile c d /\ boundary a b = boundary c d) <->
    (min 2 (min a b) = min 2 (min c d) /\ total a b = total c d) := by
  rw [cuts_iff ha hb hc hd, boundary_iff]

theorem sensor_iff (r drop : Real) :
    sensed a b drive (probe r) drop <-> r = total a b /\ drop = 1/a := by
  rw [elimination, <- response, probe_iff]
  simp [drive]

theorem identifies {r drop : Real} (h : sensed a b drive (probe r) drop)
    (g : sensed c d drive (probe r) drop) : a = c /\ b = d := by
  rw [sensor_iff] at h g
  have ha := h.2.symm.trans g.2
  have hb := h.1.symm.trans g.1
  rw [total, total, ha, add_right_inj] at hb
  simpa only [one_div, inv_inj] using And.intro ha hb

theorem witness :
    profile 3 6 = profile 4 4 /\ boundary 3 6 = boundary 4 4 /\
    sensed 3 6 drive (probe (1/2)) (1/3) /\ sensed 4 4 drive (probe (1/2)) (1/4) /\
    Ne (1/3 : Real) (1/4) := by
  rw [cuts_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      boundary_iff, sensor_iff, sensor_iff]
  norm_num [total]

end Discovery.Series
