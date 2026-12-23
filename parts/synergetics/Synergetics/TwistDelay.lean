import Synergetics.BoxLocal
import Synergetics.BoxTwist
import Synergetics.TwistSites
import Synergetics.DoubleRenewal
import Synergetics.RationalTrig

/-!
# When equal lengths and equal individual histories are insufficient

The two vacancy choices differ by opposite quarter turns about the
longitudinal axis. They have the same endpoint keys and even the
same Gram matrix over the rationals. At lengths strictly below `first`
the connecting counts in the crystal agree with those in the box.

Keep the start fixed and rotate its last two coordinates by
opposite quarter turns at the far end. The targets have the same
key. They give equal squared distances from the start and equal
spreads of the two position vectors. See [Wildberger2017], p. 48,
for the metric definitions.

For scale at least seven choose the transverse parameter two or
three so that twice the slack plus that parameter equals the
scale plus one. The two targets then give equal connecting counts
and equal surviving walk totals at every length strictly below
`first`. The box symmetry holds at all lengths. In the crystal,
`hits_before` and `deleted_before` use the margin before the
diagonal cuts can affect the comparison. They leave equality
at the threshold open.

References
[Wildberger2017] N. J. Wildberger.
Rational Trigonometry in Higher Dimensions and a Diagonal Rule for 2-planes in Four-dimensional
space.
KoG 21, 47-54, 2017. doi:10.31896/k.21.2
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC Synergetics.RationalTrig

variable {m a s n : ℕ}

/-- Select the scale, transverse parameter and integral slack for the pair construction. -/
def Valid (m a s : ℕ) : Prop := 7 ≤ m ∧ (a = 2 ∨ a = 3) ∧ 2*s+a=m+1

/-- Both pairs lie inside the crystal and have distinct endpoints under the parameter conditions. -/
theorem sites (e : Valid m a s) :
    Inside m (start m a) ∧ Inside m (target m a) ∧ Inside m (other m a) ∧
    start m a ≠ target m a ∧ start m a ≠ other m a := by
  simp only [Valid,start,target,other,Inside,peak,mass,Nat.max_le,ne_eq,Prod.mk.injEq] at *
  omega

/-- Negating the two transverse coordinates preserves the target key. -/
theorem same_key (m a : ℕ) : key (target m a) = key (other m a) := by
  simp only [key,target,other,peak,low,mass,Int.natAbs_neg]

/-- The embedding here uses unscaled lattice coordinates. -/
def vec (p : FCC.Point) : Fin 3 → ℚ := ![(p.1:ℚ),(p.2.1:ℚ),(p.2.2:ℚ)]

/-- The two targets have equal squared lengths and equal inner products with the start vector. -/
theorem same_gram (m a : ℕ) :
    q (vec (target m a)) = q (vec (other m a)) ∧
    vec (start m a) ⬝ᵥ vec (target m a) = vec (start m a) ⬝ᵥ vec (other m a) := by
  norm_num [vec,q,dotProduct,Fin.sum_univ_three,start,target,other,Matrix.cons_val_two]

/-- The common Gram data give equal squared distances and equal spreads from the start vector. -/
theorem same_metric (m a : ℕ) :
    quadrance (vec (start m a)) (vec (target m a)) =
      quadrance (vec (start m a)) (vec (other m a)) ∧
    spread (vec (start m a)) (vec (target m a)) =
      spread (vec (start m a)) (vec (other m a)) := by
  obtain ⟨l,d⟩ := same_gram m a
  constructor
  · rw [quadrance,quadrance,q_sub,q_sub,dotProduct_comm _ (vec (start m a)),
      dotProduct_comm (vec (other m a)) (vec (start m a)),l,d]
  · rw [spread,spread,gram,gram,l,d]

/-- In the coordinate box the opposite quarter turns give equal connecting counts at every length. -/
theorem box_identical (m a t : ℕ) :
    boxHit m (target m a) t (start m a) = boxHit m (other m a) t (start m a) := by
  simpa only [start,target,other] using box_twist m t (2*m) (-2*(m:ℤ)+2) a 1

/-- The cap estimates guarantee agreement with the box below this cutoff. -/
def first (m : ℕ) : ℕ := (9*m-5)/2

/-- For valid parameters the cutoff is the axial gap plus the slack. -/
theorem first_eq (e : Valid m a s) : first m = 4*m-2+s := by
  unfold first
  unfold Valid at e
  omega

/-- Before the cutoff the two crystal counts equal their respective box counts and hence each other. -/
theorem hits_before (e : Valid m a s) (hn : n < first m) :
    (crystal m).hit (target m a) n (start m a) =
    (crystal m).hit (other m a) n (start m a) := by
  obtain ⟨hp,hq,hr,_⟩ := sites e
  rw [first_eq e] at hn
  -- Use the two cap inequalities for each target to pass from crystal walks to box walks.
  have l (w : FCC.Point) (hw : w = target m a ∨ w = other m a) :
      (crystal m).hit w n (start m a) = boxHit m w n (start m a) := by
    apply hit_eq_box_caps hp
    all_goals
      rcases hw with rfl | rfl <;> simp only [start,target,other,Valid] at * <;> omega
  rw [l _ (.inl rfl),l _ (.inr rfl),box_identical]

/-- Removing the start and either target leaves the same total number of walks at every earlier length.
-/
theorem deleted_before (e : Valid m a s) (hn : n < first m) :
    deletedPair m (start m a) (target m a) n =
    deletedPair m (start m a) (other m a) n := by
  obtain ⟨hp,hq,hr,hpq,hpr⟩ := sites e
  -- Both endpoint keys agree, so the complete earlier connecting history determines the surviving
  -- total.
  apply (pair_history_iff_hit hp hq hp hr hpq hpr rfl (same_key m a) n).mpr _ n le_rfl
  exact fun i hi => hits_before e (lt_of_le_of_lt hi hn)

end Synergetics.Vacancy.Twist
