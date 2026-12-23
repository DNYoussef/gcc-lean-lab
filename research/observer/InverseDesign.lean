import Directional

/-! Inverting directional recovery certificates. The tests below have
calibrated directions. A threshold sweep is stronger than a single bit. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Inverse
open Observer.Directional QuantumInfo.Born Finset

def sameLine (x z y w : Real) : Prop :=
  (x = y /\ z = w) \/ (x = -y /\ z = -w)

def sameTest (a b x z y w : Real) : Prop :=
  forall r : Real, 0 <= r ->
    (2*r < abs (a*x+b*z) <-> 2*r < abs (a*y+b*w))

theorem magnitude (a b x z y w : Real) :
    sameTest a b x z y w <-> (a*x+b*z)^2 = (a*y+b*w)^2 := by
  constructor
  . intro h
    have e : abs (a*x+b*z) = abs (a*y+b*w) := by
      apply le_antisymm
      . by_contra! small
        have k := (h (abs (a*y+b*w)/2) (by positivity)).mp (by linarith)
        linarith
      by_contra! small
      have k := (h (abs (a*x+b*z)/2) (by positivity)).mpr (by linarith)
      linarith
    rw [<- sq_abs, e, sq_abs]
  intro h r _
  rw [abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h)]

/-- The two axes and a mixed unit direction recover a labelled sensor
up to swapping its binary outcomes. No unit length assumption is needed. -/
theorem three (x z y w : Real) :
    sameTest 1 0 x z y w /\ sameTest 0 1 x z y w /\
      sameTest (3/5) (4/5) x z y w <-> sameLine x z y w := by
  simp only [magnitude,one_mul,zero_mul,add_zero,zero_add]
  constructor
  . intro h
    have cross : x*z = y*w := by linarith only [h.1,h.2.1,h.2.2]
    unfold sameLine
    by_cases a : x = 0
    . have b : y = 0 := by nlinarith [h.1]
      simpa [a,b] using (sq_eq_sq_iff_eq_or_eq_neg.mp h.2.1)
    cases sq_eq_sq_iff_eq_or_eq_neg.mp h.1 with
    | inl eq =>
      subst y
      exact Or.inl (And.intro rfl (by apply sub_eq_zero.mp; apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left a; linarith))
    | inr eq =>
      right
      refine And.intro eq ?_
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show x * _ = 0 from ?_)).resolve_left a
      rw [eq] at cross
      rw [eq]
      linarith
  intro h
  rcases h with (h|h) <;> rw [h.1,h.2] <;> constructor
  all_goals try constructor
  all_goals ring

private theorem normal (a b : Real) :
    Exists fun u : Real => Exists fun v : Real =>
      disk u v /\ Ne (u,v) (0,0) /\ a*u+b*v = 0 := by
  by_cases zero : a^2+b^2 = 0
  . have x : a = 0 := by nlinarith [sq_nonneg b]
    exact Exists.intro 1 (Exists.intro 0 (by norm_num [disk,x]))
  let r := Real.sqrt (a^2+b^2)
  have e : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm zero))
  have unit : (-b/r)^2+(a/r)^2 = 1 := by
    field_simp
    linarith
  refine Exists.intro (-b/r) (Exists.intro (a/r) (And.intro unit.le (And.intro ?_ ?_)))
  . intro h
    simp only [Prod.mk.injEq] at h
    rw [h.1,h.2] at unit
    norm_num at unit
  ring

/-- Two directions fixed in advance always miss some physically valid
pair of sensors. Even all error thresholds on both directions fail. -/
theorem two_fail (a b c d : Real) :
    Exists fun x => Exists fun z => Exists fun y => Exists fun w =>
    disk x z /\ disk y w /\ sameTest a b x z y w /\ sameTest c d x z y w /\
      Not (sameLine x z y w) := by
  apply Exists.elim (normal a b)
  intro u h
  apply Exists.elim h
  intro v l
  apply Exists.elim (normal c d)
  intro m k
  apply Exists.elim k
  intro n r
  refine Exists.intro ((u+m)/2) (Exists.intro ((v+n)/2)
    (Exists.intro ((u-m)/2) (Exists.intro ((v-n)/2) ?_)))
  have f := l.1
  have g := r.1
  unfold disk at f g
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . unfold disk
    nlinarith [sq_nonneg (u-m),sq_nonneg (v-n)]
  . unfold disk
    nlinarith [sq_nonneg (u+m),sq_nonneg (v+n)]
  . rw [magnitude,sq_eq_sq_iff_eq_or_eq_neg]
    right
    linarith only [l.2.2]
  . rw [magnitude,sq_eq_sq_iff_eq_or_eq_neg]
    left
    linarith only [r.2.2]
  intro bad
  cases bad with
  | inl e => exact r.2.1 (Prod.ext (by dsimp; linarith [e.1]) (by dsimp; linarith [e.2]))
  | inr e => exact l.2.1 (Prod.ext (by dsimp; linarith [e.1]) (by dsimp; linarith [e.2]))

variable {I : Type} (s : Finset I)

/-- With no labels, sweeping the erasure budget recovers the number
of sensors parallel to each test line for nonzero test directions.
A zero sensor counts on every line. -/
theorem blind_count (x z y w : I -> Real) (a b : Real) :
    (forall e, clears s x z (fun _ => 0) e 0 (-b) a <->
      clears s y w (fun _ => 0) e 0 (-b) a) <->
    (s.filter (fun i => a*z i-b*x i = 0)).card =
      (s.filter (fun i => a*w i-b*y i = 0)).card := by
  have h := card_filter_add_card_filter_not (s := s) (fun i => a*z i-b*x i = 0)
  have k := card_filter_add_card_filter_not (s := s) (fun i => a*w i-b*y i = 0)
  simp only [clears,mul_zero,add_zero,abs_pos,ne_eq,neg_mul,neg_add_eq_sub]
  constructor
  . intro iff
    have l := iff (s.filter (fun i => Not (a*z i-b*x i = 0))).card
    have r := iff (s.filter (fun i => Not (a*w i-b*y i = 0))).card
    omega
  intro eq e
  omega

/-- Whatever the design, at least one sensor can be blinded by a
direction. This bound on covers transfers through the equivalences
in Directional under their respective hypotheses. The disk model
requires valid sensors and 0 < d <= 1. -/
theorem necessary (x z err : I -> Real) (e t : Nat) {d : Real} (hd : 0 < d)
    (he : forall i, 0 <= err i) (h : covers s x z err e t d) :
    e + 2*t + 2 <= s.card := by
  classical
  have axes := h d 0 (by ring)
  have n : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le axes
    (card_filter_le _ _))
  apply Exists.elim (card_pos.mp n)
  intro i hi
  have silent : Exists fun a : Real => Exists fun b : Real =>
      a^2+b^2 = d^2 /\ a*x i+b*z i = 0 := by
    let r := Real.sqrt ((x i)^2+(z i)^2)
    have rs : r^2 = (x i)^2+(z i)^2 := Real.sq_sqrt (by positivity)
    by_cases zero : r = 0
    . have hx : x i = 0 := by nlinarith [sq_nonneg (z i)]
      exact Exists.intro d (Exists.intro 0 (by simp [hx]))
    refine Exists.intro (d/r * (-z i)) (Exists.intro (d/r*x i) (And.intro ?_ (by ring)))
    rw [mul_pow,mul_pow,neg_sq,<- mul_add,add_comm ((z i)^2),<- rs,div_pow,div_mul_eq_mul_div]
    field_simp
  apply Exists.elim silent
  intro a p
  apply Exists.elim p
  intro b k
  have bound : e + 2*t < (s.erase i).card := by
    apply lt_of_lt_of_le (h a b k.1)
    apply card_le_card
    intro j hj
    have v := mem_filter.mp hj
    refine mem_erase.mpr (And.intro ?_ v.1)
    intro eq
    subst j
    have bad := v.2
    rw [k.2,abs_zero] at bad
    linarith [he i]
  rw [card_erase_of_mem hi] at bound
  omega

end Observer.Inverse
