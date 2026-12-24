import Synergetics.RationalSpace
import Mathlib.Tactic.FinCases

/- Closed tetrahedra, including their faces and interiors. The lab normalizes
   edgeSq to half the usual squared Euclidean length. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics Synergetics.RationalTrig

abbrev Piece := Fin 4 -> Point

def Regular (p : Piece) (q : Real) : Prop :=
  0 < q /\
  edgeSq (p 0) (p 1) = q /\ edgeSq (p 0) (p 2) = q /\ edgeSq (p 0) (p 3) = q /\
  edgeSq (p 2) (p 3) = q /\ edgeSq (p 3) (p 1) = q /\ edgeSq (p 1) (p 2) = q

theorem solid {p : Piece} {q : Real} (e : Regular p q) :
    tv (p 0) (p 1) (p 2) (p 3) ^ 2 = q ^ 3 /\ 0 < q ^ 3 := by
  unfold Regular at e
  have h := e.1
  have a := e.2.1
  have b := e.2.2.1
  have c := e.2.2.2.1
  have d := e.2.2.2.2.1
  have g := e.2.2.2.2.2.1
  have f := e.2.2.2.2.2.2
  have v := six_edges (p 0) (p 1) (p 2) (p 3)
  rw [a,b,c,d,g,f,tetraDelta] at v
  exact And.intro (by linarith only [v]) (pow_pos h 3)

def Inside (p : Piece) (x : Point) : Prop :=
  exists w : Fin 4 -> Real, (forall i, 0 <= w i) /\ Finset.univ.sum w = 1 /\
    forall j, x j = Finset.univ.sum (fun i => w i * p i j)

theorem corner (p : Piece) (i : Fin 4) : Inside p (p i) := by
  refine Exists.intro (fun k => if i = k then 1 else 0) ?_
  simp [ite_mul]
  intro k
  split <;> norm_num

def Meet (p q : Piece) (z : Point) : Prop :=
  (exists i, p i = z) /\ (exists j, q j = z) /\
    forall x, Inside p x /\ Inside q x <-> x = z

def level (v x : Point) : Real := v 0 * x 0 + v 1 * x 1 + v 2 * x 2

private theorem average {p : Piece} {x : Point} {w : Fin 4 -> Real}
    (v : Point) (hx : forall j, x j = Finset.univ.sum (fun i => w i * p i j)) :
    level v x = Finset.univ.sum (fun i => w i * level v (p i)) := by
  simp only [level, hx, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm]

theorem lower {p : Piece} {x : Point} (v : Point) (t : Real)
    (bound : forall i, t <= level v (p i)) (h : Inside p x) : t <= level v x := by
  cases h
  rename_i w pkt
  have hw := pkt.1
  have hn := pkt.2.1
  have hx := pkt.2.2
  rw [average v hx]
  have a := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i))
  rw [<- Finset.sum_mul, hn, one_mul] at a
  exact a

-- Only the first solid needs a unique supporting vertex.
theorem touch {p q : Piece} {z : Point} (v : Point) (t : Real) (i j : Fin 4)
    (hi : p i = z) (hj : q j = z) (top : level v z = t)
    (other : forall k, Ne k i -> level v (p k) < t)
    (bot : forall k, t <= level v (q k)) : Meet p q z := by
  refine And.intro (Exists.intro i hi) (And.intro (Exists.intro j hj) ?_)
  intro x
  constructor
  case mpr =>
    rintro rfl
    exact And.intro (by rw [<- hi]; exact corner p i) (by rw [<- hj]; exact corner q j)
  case mp =>
    intro h
    have hp := h.1
    have hq := h.2
    cases hp
    rename_i w pkt
    have hw := pkt.1
    have hn := pkt.2.1
    have hx := pkt.2.2
    have bd : forall k, level v (p k) <= t := by
      intro k
      by_cases h : k = i
      case pos => rw [h,hi,top]
      case neg => exact le_of_lt (other k h)
    have lt := lower v t bot hq
    rw [average v hx] at lt
    have right : Finset.univ.sum (fun k => w k * t) = t := by
      rw [<- Finset.sum_mul, hn, one_mul]
    have each := fun k (_ : Membership.mem (Finset.univ : Finset (Fin 4)) k) =>
      mul_le_mul_of_nonneg_left (bd k) (hw k)
    have close := (Finset.sum_eq_sum_iff_of_le each).mp
      (le_antisymm (Finset.sum_le_sum each) (right.le.trans lt))
    have zero : forall k, Ne k i -> w k = 0 := by
      intro k hk
      by_contra ne
      have bad := mul_lt_mul_of_pos_left (other k hk) (lt_of_le_of_ne (hw k) (Ne.symm ne))
      exact (ne_of_lt bad) (close k (Finset.mem_univ k))
    funext l
    rw [hx]
    calc
      _ = Finset.univ.sum (fun k => w k * z l) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = i
        case pos => rw [h,hi]
        case neg => rw [zero k h,zero_mul,zero_mul]
      _ = z l := by rw [<- Finset.sum_mul, hn, one_mul]

end Fuller.Placement
