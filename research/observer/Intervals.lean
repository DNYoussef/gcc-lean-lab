import Frames
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-! Count events and weakly ordered pairs inside an observed window.
The decoder never reads a coordinate. The correctness theorem needs a
complete two-chain chart, including every point in the rectangle. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset
variable {E : Type} [PartialOrder E] [DecidableLE E]

def pairs (s : Finset E) : Nat :=
  s.sum fun y => (s.filter (fun x => x <= y)).card

def size (s : Finset E) : Real :=
  2 * s.card + 2 - 4 * (pairs s : Real) / s.card

def interval (s : Finset E) (a b : E) : Real :=
  if a <= b \/ b <= a then size s else -size s

abbrev Grid := Prod Nat Nat

theorem relabel (s : Finset E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y) :
    pairs (s.image f) = pairs s := by
  have inj : Function.Injective f := by
    intro x y h
    exact le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge)
  unfold pairs
  rw [sum_image (inj.injOn)]
  apply sum_congr rfl
  intro y _
  have h : (s.image f).filter (fun z => z <= f y) =
      (s.filter (fun x => x <= y)).image f := by
    ext z
    constructor
    . intro hz
      cases mem_image.mp (mem_filter.mp hz).1
      rename_i x hx
      exact mem_image.mpr (Exists.intro x (And.intro (mem_filter.mpr
        (And.intro hx.1 ((hf x y).mp (hx.2.le.trans (mem_filter.mp hz).2)))) hx.2))
    . intro hz
      cases mem_image.mp hz
      rename_i x hx
      exact mem_filter.mpr (And.intro (mem_image.mpr (Exists.intro x (And.intro
        (mem_filter.mp hx.1).1 hx.2))) (hx.2.ge.trans ((hf x y).mpr (mem_filter.mp hx.1).2)))
  rw [h,card_image_of_injective _ inj]

private theorem triangular (s : Finset Nat) :
    2 * pairs s = s.card * (s.card + 1) := by
  induction s using Finset.induction_on_max with
  | h0 => simp [pairs]
  | step a s high ih =>
    have out : Not (Membership.mem s a) := fun h => lt_irrefl a (high a h)
    have eq : pairs (insert a s) = (s.card+1) + pairs s := by
      unfold pairs
      rw [sum_insert out]
      congr 1
      . rw [filter_true_of_mem,card_insert_of_notMem out]
        intro x hx
        rcases mem_insert.mp hx with h | h
        . exact h.le
        . exact (high x h).le
      . apply sum_congr rfl
        intro y hy
        rw [filter_insert, if_neg (not_le_of_gt (high y hy))]
    rw [eq,card_insert_of_notMem out]
    nlinarith

theorem rectangle (u v : Finset Nat) :
    4 * pairs (SProd.sprod u v) = (u.card * (u.card+1)) * (v.card * (v.card+1)) := by
  have fact : pairs (SProd.sprod u v) = pairs u * pairs v := by
    unfold pairs
    rw [sum_product, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    have h : (SProd.sprod u v).filter (fun p => p <= (a,b)) =
        SProd.sprod (u.filter (fun x => x <= a)) (v.filter (fun y => y <= b)) := by
      ext p
      simp only [mem_filter,mem_product,Prod.le_def]
      tauto
    rw [h,card_product]
  rw [fact,<- triangular,<- triangular]
  ring

private theorem line (a b : Nat) :
    ((uIcc a b).card : Real) = abs ((b : Real) - a) + 1 := by
  change ((Icc (min a b) (max a b)).card : Real) = _
  rw [Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  rcases le_total (a : Real) (b : Real) with h | h
  . rw [min_eq_left h,max_eq_right h,abs_of_nonneg (by exact sub_nonneg.mpr h)]
    ring
  . rw [min_eq_right h,max_eq_left h,abs_of_nonpos (by exact sub_nonpos.mpr h)]
    ring

theorem volume (a b : Grid) : size (uIcc a b) =
    abs ((b.1 : Real) - a.1) * abs ((b.2 : Real) - a.2) := by
  let u := uIcc a.1 b.1
  let v := uIcc a.2 b.2
  have h : 4 * (pairs (SProd.sprod u v) : Real) =
      (u.card * ((u.card : Real)+1)) * (v.card * ((v.card : Real)+1)) := by
    exact_mod_cast rectangle u v
  have hu : (u.card : Real) = _ := line a.1 b.1
  have hv : (v.card : Real) = _ := line a.2 b.2
  change size (SProd.sprod u v) = _
  unfold size
  rw [h,card_product,Nat.cast_mul,hu,hv]
  have h1 := abs_nonneg ((b.1 : Real) - a.1)
  have h2 := abs_nonneg ((b.2 : Real) - a.2)
  field_simp
  ring

/-- Time and space coordinates for the comparison, in unit ticks. -/
def chart (a : Grid) : Prod Real Real :=
  (((a.1 : Real)+a.2)/2, ((a.1 : Real)-a.2)/2)

def square (a b : Prod Real Real) := (b.1-a.1)^2 - (b.2-a.2)^2

theorem causal (a b : Grid) :
    Observer.Frames.reaches (chart a) (chart b) <-> a <= b := by
  simp only [Observer.Frames.reaches,Observer.Frames.light_cone,chart,Prod.fst_sub,
    Prod.snd_sub,Real.norm_eq_abs,abs_le,Prod.le_def]
  have cast (i j : Nat) : (i : Real) <= j <-> i <= j := Nat.cast_le
  rw [<- cast a.1 b.1, <- cast a.2 b.2]
  constructor <;> intro h <;> constructor <;> linarith

private theorem sign (a b : Grid) :
    interval (uIcc a b) a b = square (chart a) (chart b) := by
  have eq : square (chart a) (chart b) =
      ((b.1 : Real)-a.1) * ((b.2 : Real)-a.2) := by unfold square chart; dsimp; ring
  rw [interval,volume,eq,<- abs_mul]
  split
  . rename_i h
    apply abs_of_nonneg
    rcases h with h | h
    . exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.1))
        (sub_nonneg.mpr (Nat.cast_le.mpr h.2))
    . exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.1))
        (sub_nonpos.mpr (Nat.cast_le.mpr h.2))
  . rename_i h
    rw [abs_of_nonpos,neg_neg]
    simp only [Prod.le_def] at h
    by_cases hx : a.1 <= b.1
    . have hy : b.2 <= a.2 := by omega
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr hx))
        (sub_nonpos.mpr (Nat.cast_le.mpr hy))
    . have hy : a.2 <= b.2 := by omega
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hx)))
        (sub_nonneg.mpr (Nat.cast_le.mpr hy))

/-- The observable is the order on s and the two marked events.
The chart certifies the model, but the decoder does not query it. -/
theorem recover (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (full : s.image f = uIcc (f a) (f b)) :
    interval s a b = square (chart (f a)) (chart (f b)) := by
  have inj : Function.Injective f := by
    intro x y h
    exact le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge)
  rw [<- sign,<- full]
  simp only [interval,size,hf,relabel s f hf,card_image_of_injective s inj]

/-- Any two complete grid explanations of this order give the same
squared separation, even if their coordinates are different. -/
theorem unique_square (s : Finset E) (a b : E) (f g : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (hg : forall x y, g x <= g y <-> x <= y)
    (fullf : s.image f = uIcc (f a) (f b))
    (fullg : s.image g = uIcc (g a) (g b)) :
    square (chart (f a)) (chart (f b)) = square (chart (g a)) (chart (g b)) :=
  (recover s a b f hf fullf).symm.trans (recover s a b g hg fullg)

omit [PartialOrder E] [DecidableLE E] in
/-- Test completeness when the rectangle boundaries are known. -/
theorem complete_iff (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : Function.Injective f)
    (inside : Subset (s.image f) (uIcc (f a) (f b))) :
    s.image f = uIcc (f a) (f b) <->
      s.card = (uIcc (f a).1 (f b).1).card * (uIcc (f a).2 (f b).2).card := by
  rw [<- card_uIcc_prod, <- card_image_of_injective s hf]
  exact Iff.intro (fun h => congrArg Finset.card h)
    (fun h => eq_of_subset_of_card_le inside h.ge)

/-- Six observed events and eighteen weakly ordered pairs can give
a perfect-looking but incorrect result if the rectangle has holes. -/
def missing : Finset Grid := {(0,0),(1,0),(2,0),(3,0),(0,1),(4,2)}

theorem collision :
    missing.card = 6 /\ pairs missing = 18 /\
    (uIcc (0,0) (1,2) : Finset Grid).card = 6 /\
    pairs (uIcc (0,0) (1,2) : Finset Grid) = 18 /\
    interval missing (0,0) (4,2) = 2 /\
    square (chart (0,0)) (chart (4,2)) = 8 := by
  have m : missing.card = 6 /\ pairs missing = 18 := by decide +kernel
  refine And.intro m.1 (And.intro m.2 (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) (And.intro ?_ ?_))))
  . rw [interval,if_pos (by decide),size,m.1,m.2]
    norm_num
  . norm_num [square,chart]

/-- Calibrating one interval does not fix hidden gaps elsewhere. -/
def skip (a : Grid) : Grid :=
  (if a.1 <= 1 then a.1 else a.1+1, a.2)

theorem invisible_gap :
    (forall a b, skip a <= skip b <-> a <= b) /\
    square (chart (skip (0,0))) (chart (skip (1,1))) = 1 /\
    square (chart (0,0)) (chart (1,1)) = 1 /\
    square (chart (skip (1,1))) (chart (skip (2,2))) = 2 /\
    square (chart (1,1)) (chart (2,2)) = 1 := by
  constructor
  . intro a b
    simp only [skip,Prod.le_def]
    split_ifs <;> omega
  . norm_num [square,chart,skip]

/-- The first two readings use the same six events and eighteen pairs
with different marks. The last uses a six-event chain with twenty-one
pairs and interval zero. -/
theorem diagonals :
    interval (uIcc (0,0) (1,2) : Finset Grid) (0,0) (1,2) = 2 /\
    interval (uIcc (0,0) (1,2) : Finset Grid) (1,0) (0,2) = -2 /\
    interval (uIcc (0,0) (0,5) : Finset Grid) (0,0) (0,5) = 0 := by
  have flip : (uIcc (0,0) (1,2) : Finset Grid) = uIcc (1,0) (0,2) := by decide +kernel
  constructor
  . rw [sign]; norm_num [square,chart]
  . rw [flip,sign,sign]
    norm_num [square,chart]

/-- Each incomparable pair contributes once from each endpoint. -/
def apart (s : Finset E) : Nat :=
  s.sum fun y => (s.filter (fun x => Not (x <= y) /\ Not (y <= x))).card

theorem accounting (s : Finset E) :
    2 * pairs s + apart s = s.card * s.card + s.card := by
  classical
  let before (x y : E) : Nat := if x <= y then 1 else 0
  let free (x y : E) : Nat := if Not (x <= y) /\ Not (y <= x) then 1 else 0
  have row (y : E) (hy : Membership.mem s y) :
      (s.sum fun x => before x y) + (s.sum fun x => before y x) +
      (s.sum fun x => free x y) = s.card + 1 := by
    rw [<- sum_add_distrib,<- sum_add_distrib]
    have eq (x : E) : before x y + before y x + free x y =
        1 + (if x = y then 1 else 0) := by
      unfold before free
      by_cases e : x = y
      . simp [e]
      by_cases a : x <= y
      . have b : Not (y <= x) := fun h => e (le_antisymm a h)
        simp [a,b,e]
      by_cases b : y <= x <;> simp [a,b,e]
    simp_rw [eq]
    rw [sum_add_distrib]
    simp [hy]
  have total := sum_congr (Eq.refl s) row
  rw [sum_add_distrib,sum_add_distrib,
    sum_comm (f := fun y x => before y x)] at total
  simp only [before,free,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at total
  unfold pairs apart
  rw [two_mul]
  rw [mul_add,mul_one] at total
  exact total

theorem average (s : Finset E) (ne : s.Nonempty) :
    size s = 2 * (apart s : Real) / s.card := by
  have h : 2 * (pairs s : Real) + apart s = (s.card : Real) * s.card + s.card :=
    by exact_mod_cast accounting s
  have n : 0 < (s.card : Real) := by exact_mod_cast card_pos.mpr ne
  unfold size
  field_simp
  linarith

/-- Magnitude from incomparability alone. Recover the sign separately
from whether the two marked endpoints are comparable. -/
theorem from_incomparability (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (full : s.image f = uIcc (f a) (f b)) :
    abs (square (chart (f a)) (chart (f b))) = 2 * (apart s : Real) / s.card := by
  have ne : s.Nonempty := image_nonempty.mp (by rw [full]; exact nonempty_uIcc)
  rw [<- recover s a b f hf full,interval,average s ne]
  split <;> simp [abs_of_nonneg (show 0 <= 2 * (apart s : Real) / s.card by positivity)]

end Observer.Intervals
#print axioms Observer.Intervals.accounting
#print axioms Observer.Intervals.average
#print axioms Observer.Intervals.from_incomparability
#print axioms Observer.Intervals.diagonals
#print axioms Observer.Intervals.unique_square
#print axioms Observer.Intervals.relabel
#print axioms Observer.Intervals.rectangle
#print axioms Observer.Intervals.volume
#print axioms Observer.Intervals.causal
#print axioms Observer.Intervals.recover
#print axioms Observer.Intervals.complete_iff
#print axioms Observer.Intervals.collision
#print axioms Observer.Intervals.invisible_gap
