import Recon.Transfer
import Bridge.Tiny

/-!
What this file proves, in plain words. The E8 case of the abstract theory of `Recon.Counts`. Let
`P` be a family of 240 unit vectors in R^8 such that the vectors at any two distinct indices have
inner product at most 1/2 ("admissible"). Doubling the inner products, `scale P` is a signed matrix
with `d = 2` (`code`): the diagonal is 2, the off-diagonal entries are `-2, -1, 0, 1`, every
vector has an antipode, and any two vectors at distinct, non-antipodal indices have a common
contact. The common-contact counts at the levels `1, -1, 0` are `27, 1, 12`
(`counts`, the table `table8`), and each contact row has 56 elements (`deg`). Hence counts recoded by
`f` identify `scale P` among signed matrices on the same indices with `d = 2`, table `table8` and
row size 56, iff `f 27 != f 1` (`recover`), the E8 form of `recoding`.

Idea of the argument. The facts about optimal 240-vector codes (angles, antipodes, the 56 contacts
and the count table) are the repo's classification (`optimal_angles`, `optimal_antipodal`,
`optimal_distribution`, `table`), and `positive_meeting` of `Bridge.Coarse`. This file only checks
that they say what `Signed`, `hasTable` and `regular` ask, after doubling the inner products so that
the contact level becomes 1; then `recoding` applies.

Comparison with the literature. For E8 roots of squared length 2, [BrowneOCathain2026],
Definition 3.1, p. 4, joins two roots when their difference is a root. Proposition 3.8,
pp. 6-7, identifies this with inner product 1, and Table 1, p. 8, gives degree 56.

A contact pair is an edge of the root polytope and a triangular face gives a mutually
contacting triple ([WinterVanLuijk2021], Proposition 2, p. 1971). Conversely, if `x,y,z`
have pairwise inner product 1, the linear functional given by dot product with `x+y+z`
is 4 at each of them and at most 3 at every other root. It therefore exposes their
triangle as a face. The polytope has 6720 edges and 60480 triangles, and the Weyl group
acts transitively on edges (Corollary 1, p. 1972, and Proposition 4, p. 1973).
Thus each edge lies in `3 * 60480 / 6720 = 27` triangles, one per common contact.
See Bridge.Geometry for the other counts in the classical system. For any admissible
family in this file, `counts` applies `Observations.Contacts.table` to unit vectors and
doubles the inner-product levels.

References.
[BrowneOCathain2026] P. J. Browne and P. O Cathain, "Cliques in graphs constructed from Strongly
Orthogonal Subsets in exceptional root systems", arXiv:2604.02983 v1, 2026.
[WinterVanLuijk2021] R. Winter and R. van Luijk, "The Action of the Weyl Group on the E8
Root System", Graphs and Combinatorics 37 (2021), 1965-2064, doi:10.1007/s00373-021-02315-8.
-/
noncomputable section
namespace Recon.Eight
open Bridge.Carrier Bridge.Coarse Synergetics.RationalTrig.Kissing Observations.Contacts
variable {I : Type*} [Fintype I] {P : I → Fin 8 → ℝ} (hp : admissible P)
  (size : Fintype.card I = 240)
/-- Twice the inner product of the vectors `P i` and `P j`. For an admissible family of 240 vectors
the off-diagonal entries lie in `{-2, -1, 0, 1}` (`code`). -/
def scale (P : I → Fin 8 → ℝ) : Gram I := fun i j => 2*(P i ⬝ᵥ P j)
/-- The count table for distinct pairs of an admissible 240-vector family: 27 at level 1, 1 at level
-1, 12 at level 0 and 0 at level -2; it returns 0 at every other input. -/
def table8 (x : ℝ) : ℕ :=
  if x = 1 then 27 else if x = -1 then 1 else if x = 0 then 12 else 0

/-- The count of `scale P` is the repo's `common`: the entry `2 (P i . P k) = 1` is the same as
`P i . P k = 1/2`, which defines a contact. -/
theorem c (P : I → Fin 8 → ℝ) (i j : I) : count (scale P) i j = common P i j := by
  unfold count common
  congr 1
  ext k
  have h (v : ℝ) : 2*v = 1 ↔ v = 1/2 := by constructor <;> intro e <;> linarith
  simp only [Finset.mem_filter,scale,h]

include hp size
/-- For an admissible family of 240 vectors, `scale P` is signed with `d = 2`. The diagonal is
`2 * 1`; the levels are `2 * (-1), 2 * (-1/2), 0, 2 * (1/2)` (`optimal_angles`); the antipode of `i`
has the negated row (`optimal_antipodal`); non-antipodal vectors have a common contact
(`positive_meeting`); and some pair is at level 1 because a vector has 56 contacts. -/
theorem code : Signed (scale P) 2 := by
  -- the seven fields of `Signed`: `2 > 1`, diagonal, symmetry, levels, antipode, meeting, a live pair
  refine ⟨by norm_num,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h : P i ⬝ᵥ P i = 1 := hp.1 i
    rw [scale,h,mul_one]
  · intro i j; rw [scale,scale,dotProduct_comm]
  · intro i j ne
    rcases optimal_angles P hp.1 hp.2 size i j ne with z|z|z|z <;> norm_num [scale,z]
  · intro i
    obtain ⟨j,e⟩ := optimal_antipodal P hp.1 hp.2 size i
    exact ⟨j,fun k => by rw [scale,scale,← e,neg_dotProduct,mul_neg]⟩
  · intro i j ne bad
    obtain ⟨k,u,v⟩ := positive_meeting hp size i j ne (fun z =>
      bad (by rw [scale,(Bridge.Coarse.opposite hp i j).mpr z];norm_num))
    exact ⟨k,by norm_num [scale,u,v]⟩
  -- some pair at level 1: the index type is nonempty (240 elements), the vector `i` has 56 contacts
  -- (`optimal_distribution`), so it has a contact `j` with `P i . P j = 1/2`
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have t := (optimal_distribution P hp.1 hp.2 size i).2.2.2
  unfold Synergetics.RationalTrig.Kissing.multiplicity at t
  obtain ⟨j,h⟩ := Finset.card_pos.mp (show 0 < (neighbors P i).card by change 0 < Synergetics.RationalTrig.Kissing.multiplicity P i (1/2); rw [show Synergetics.RationalTrig.Kissing.multiplicity P i (1/2) = 56 from t];decide)
  exact ⟨i,j,by rw [scale,(Finset.mem_filter.mp h).2]; norm_num⟩

/-- The common-contact counts of `scale P` follow `table8`: by `table` the inner products
`1/2, -1/2, 0, -1` have counts `27, 1, 12, 0`, and doubling gives levels `1, -1, 0, -2`. -/
theorem counts : hasTable (scale P) table8 := by
  intro i j ne
  rw [c]
  rcases table P hp.1 hp.2 size i j ne with h|h|h|h <;> norm_num [table8,scale,h.1,h.2]

/-- For an admissible family of 240 vectors, the set `rows (scale P) i` of indices at level 1 from
`i` is the set of contacts `neighbors P i`, which has 56 elements by `optimal_distribution`. -/
theorem deg : regular (scale P) 56 := by
  intro i
  have e : rows (scale P) i = neighbors P i := by
    ext j
    simp only [rows,neighbors,Finset.mem_filter,Finset.mem_univ,true_and,scale]
    constructor <;> intro a <;> linarith
  rw [e]
  exact (optimal_distribution P hp.1 hp.2 size i).2.2.2

/-- For an admissible family of 240 vectors, the common-contact counts recoded by `f` identify
`scale P` among signed matrices on the same indices with `d = 2`, table `table8` and row size 56,
exactly when `f 27 != f 1`: this is `recoding` with `27` at level 1 and `1` at level -1. -/
theorem recover {T : Type*} (f : ℕ → T) :
    complete (scale P) 2 table8 56 (fun G i j => f (count G i j)) ↔ f 27 ≠ f 1 := by
  rw [recoding (code hp size) (counts hp size) (deg hp size) f]
  norm_num [table8]

end Recon.Eight
