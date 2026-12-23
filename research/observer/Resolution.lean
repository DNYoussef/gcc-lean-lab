import Arrivals
import Anchor
import Tomography
import PairRecovery
import LinearReading

/-! Resolution for a fixed set of accessible reports. Error bars apply to
reported expectations or calibrated contractions, not individual outcomes.
The joint result assumes exact product data. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Resolution
open Observer.Arrivals Observer.Gravity QuantumInfo QuantumInfo.Born Matrix
variable {I : Type} [DecidableEq I]

/-- Count available slots whose two closed error intervals are disjoint. -/
def count (s : Finset I) (err gain : I -> Real) (gap : Real) : Nat :=
  (s.filter (fun i => 2 * err i < abs gap * abs (gain i))).card

theorem resolution (s : Finset I) (x y err gain : I -> Real) (gap : Real)
    (he : forall i, 0 <= err i) (e t : Nat)
    (diff : forall i, x i - y i = gap * gain i) :
    Not (ambiguous s x y err e t) <-> e + 2*t < count s err gain gap := by
  rw [threshold _ _ _ _ e t he, not_le]
  simp only [count, separated, diff, abs_mul]

variable {P : Type} {R S T : P -> SymForm} {k L M : Real}

/-- An observer distinguishes the two proposed constants exactly under
this threshold. The frame, source and coupling are shared. -/
theorem gravity (h : Solves R T k L) (j : Solves S T k M)
    (s : Finset I) (p : I -> P) (a x y z err : I -> Real)
    (he : forall i, 0 <= err i) (e t : Nat) :
    Not (ambiguous s (fun i => (R (p i)).q (a i) (x i) (y i) (z i))
      (fun i => (S (p i)).q (a i) (x i) (y i) (z i)) err e t) <->
      e + 2*t < count s err (fun i => metric (a i) (x i) (y i) (z i)) (L-M) :=
  resolution _ _ _ _ _ _ he e t (fun i => transfer h j (p i) (a i) (x i) (y i) (z i))

/-- A design guarantee before seeing the data. For a target positive
separation d, the count at d suffices for every competing constant at
least d away. A shifted solution exactly d away proves necessity. -/
theorem gravity_design (h : Solves R T k L)
    (s : Finset I) (p : I -> P) (a x y z err : I -> Real)
    (he : forall i, 0 <= err i) (e t : Nat) (d : Real) (hd : 0 < d) :
    (forall S M, Solves S T k M -> d <= abs (L-M) ->
      Not (ambiguous s (fun i => (R (p i)).q (a i) (x i) (y i) (z i))
        (fun i => (S (p i)).q (a i) (x i) (y i) (z i)) err e t)) <->
      e + 2*t < count s err (fun i => metric (a i) (x i) (y i) (z i)) d := by
  constructor
  . intro design
    cases shifted_solution h (-d)
    rename_i S hs
    have diff : L - (L + -d) = d := by ring
    have bound := (gravity h hs s p a x y z err he e t).mp
      (design S _ hs (by rw [diff, abs_of_pos hd]))
    rw [diff] at bound
    exact bound
  intro base S M hs large
  apply (gravity h hs s p a x y z err he e t).mpr
  apply lt_of_lt_of_le base
  apply Finset.card_le_card
  intro i hi
  have hi' := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine And.intro hi'.1 (lt_of_lt_of_le hi'.2 ?_)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_pos hd]
  exact large

/-- The same criterion for arbitrary pairs of positive matrices with the
same nine product data. The gap is the difference in joint probabilities
for normalized states. A product setting is blind to this difference. -/
theorem joint {A B : PairOp} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (same : forall a b, QuantumInfo.Pair.data A a b = QuantumInfo.Pair.data B a b)
    (s : Finset I) (F : I -> PairOp) (err : I -> Real)
    (he : forall i, 0 <= err i) (e t : Nat) :
    Not (ambiguous s (fun i => trace (A * F i)) (fun i => trace (B * F i)) err e t) <->
      e + 2*t < count s err (fun i => trace (K * F i) / 2)
        (trace (A * effect true) - trace (B * effect true)) := by
  cases QuantumInfo.Pair.discrepancy A B ha hb same
  rename_i c hc
  apply resolution _ _ _ _ _ _ he e t
  intro i
  dsimp only
  rw [hc.2, hc.2, QuantumInfo.Pair.joint_response]
  ring

/-- Propagate two discrepancies to any prediction on the single rebit
disk. The absolute determinant controls error amplification. -/
theorem disk_bound {p q : Real -> Real -> Real} (hp : Assignment p) (hq : Assignment q)
    {x z y w u v : Real} (a : disk x z) (b : disk y w) (d : disk u v)
    (det : Ne (x*w-z*y) 0) {r s : Real}
    (h1 : abs (p x z - q x z) <= r) (h2 : abs (p y w - q y w) <= s) :
    abs (p u v - q u v) <= (abs (u*w-v*y)*r + abs (v*x-u*z)*s) / abs (x*w-z*y) := by
  have diff (i j : Real) (h : disk i j) : p i j - q i j =
      (p 1 0 - q 1 0)*i + (p 0 1 - q 0 1)*j := by
    rw [affine p hp i j h, affine q hq i j h]
    ring
  rw [mul_comm z y] at det
  rw [diff u v d, LinearReading.interpolate det u v, <- diff x z a, <- diff y w b]
  refine le_trans (LinearReading.bound _ _ h1 h2) ?_
  simp only [abs_div, div_mul_eq_mul_div, <- add_div, mul_comm y z,
    mul_comm y v, mul_comm x v, le_refl]

end Observer.Resolution
