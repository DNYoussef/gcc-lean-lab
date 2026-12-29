import PrimitiveRows
import CanonicalRows
import LiftRows
import Mathlib.RingTheory.Radical
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- The integer abc inequality, restated for four integer rows that
   satisfy Good in Points. This is a translation of statements, with no
   claim that it is new. Each side stands for the abc estimate at one fixed
   eps and K. The file proves that the two sides are equivalent. It neither
   assumes nor proves that either one holds.
   'product' contains each of the six pair determinants once in absolute value. -/
namespace FourPointStatement
open Points UniqueFactorizationMonoid

private theorem sort_three (x y z : Nat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (sum : x + y + z = 2 * max x (max y z)) :
    Exists fun a : Nat => Exists fun b : Nat =>
      0 < a /\ 0 < b /\ a.Coprime b /\ max x (max y z) = a+b /\
      x*y*z = a*b*(a+b) := by
  rcases le_total (max y z) x with h | h
  . rw [max_eq_left h] at sum
    have he : x = y+z := by omega
    refine Exists.intro y (Exists.intro z
      (And.intro hy (And.intro hz (And.intro yz (And.intro ?_ ?_)))))
    . rwa [max_eq_left h]
    . rw [he]; ring
  rw [max_eq_right h] at sum
  rcases le_total z y with h' | h'
  . rw [max_eq_left h'] at sum
    have he : y = x+z := by omega
    refine Exists.intro x (Exists.intro z
      (And.intro hx (And.intro hz (And.intro xz (And.intro ?_ ?_)))))
    . rwa [max_eq_right h, max_eq_left h']
    . rw [he]; ring
  rw [max_eq_right h'] at sum
  have he : z = x+y := by omega
  refine Exists.intro x (Exists.intro y
    (And.intro hx (And.intro hy (And.intro xy (And.intro ?_ ?_)))))
  . rwa [max_eq_right h, max_eq_right h']
  . rw [he]

/-- Every test depending only on the height and the full product transfers. -/
theorem same_data (P : Nat -> Nat -> Prop) :
    (forall a b : Nat, 0 < a -> 0 < b -> a.Coprime b -> P (a+b) (a*b*(a+b))) <->
    (forall x y z t : ZRow, Good x y z t -> P (height x y z t) (product x y z t)) := by
  constructor
  . intro test x y z t h
    have cop := PrimitiveRows.pairwise h
    have pair := sort_three (X x y z t) (Y x y z t) (Z x y z t)
      (Nat.mul_pos h.ab h.cd) (Nat.mul_pos h.ac h.bd) (Nat.mul_pos h.ad h.bc)
      cop.1 cop.2.1 cop.2.2 (LiftRows.half_sum x y z t)
    refine pair.elim fun a q => q.elim fun b r => ?_
    rw [height, product, r.2.2.2.1, r.2.2.2.2]
    exact test a b r.1 r.2.1 r.2.2.1
  intro test a b ha hb hc
  have q := CanonicalRows.from_sum ha hb hc
  refine q.elim fun x q1 => q1.elim fun y q2 =>
    q2.elim fun z q3 => q3.elim fun t rows => ?_
  have result := test x y z t rows.1
  rwa [rows.2.1, rows.2.2] at result

noncomputable def lengths (x y z t : ZRow) (g : SeparateFrames.Frame) :=
  Real.sqrt (SharedFrame.cost (LiftRows.realRow x) (LiftRows.realRow y)
    (LiftRows.realRow z) (LiftRows.realRow t) g)

/-- The bound uses one common frame. Its threshold may depend on all six
    determinants through their product. -/
theorem shared {x y z t : ZRow} (h : Good x y z t) (v : Real) :
    ((height x y z t : Real) <= v) <->
    Exists fun g : SeparateFrames.Frame => SeparateFrames.det g.1 g.2 = 1 /\
      lengths x y z t g <= v := by
  have best := LiftRows.attained h
  have pos : 0 <= (height x y z t : Real) := by positivity
  constructor
  . intro le
    refine best.1.elim fun g r => Exists.intro g (And.intro r.1 ?_)
    rwa [lengths, r.2, Real.sqrt_sq pos]
  intro result
  refine result.elim fun g r => ?_
  have bound := Real.sqrt_le_sqrt (best.2 g r.1)
  rw [Real.sqrt_sq pos] at bound
  exact bound.trans r.2

/-- The two estimates are equivalent, with the same constants on BOTH sides.
    No restriction on the sign of K or eps is needed. -/
theorem bound_iff (eps K : Real) :
    (forall a b c : Nat, 0 < a -> 0 < b -> a.Coprime b -> a+b=c ->
      (c : Real) <= K * ((radical (a*b*c) : Nat) : Real) ^ (1+eps)) <->
    (forall x y z t : ZRow, Good x y z t ->
      Exists fun g : SeparateFrames.Frame => SeparateFrames.det g.1 g.2 = 1 /\
        lengths x y z t g <= K * ((radical (product x y z t) : Nat) : Real) ^ (1+eps)) := by
  let P (h p : Nat) := (h : Real) <= K * ((radical p : Nat) : Real) ^ (1+eps)
  constructor
  . intro test x y z t h
    apply (shared h _).mp
    exact (same_data P).mp (fun a b ha hb hab => test a b (a+b) ha hb hab rfl) x y z t h
  rintro test a b c ha hb hab rfl
  exact (same_data P).mpr (fun x y z t h => (shared h _).mpr (test x y z t h)) a b ha hb hab

end FourPointStatement
#print axioms FourPointStatement.same_data
#print axioms FourPointStatement.shared
#print axioms FourPointStatement.bound_iff
