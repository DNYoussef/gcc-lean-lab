import Bridge.Arithmetic

/-! Compare three observations on any two optimal 240-direction codes.
One list of positive integer inputs is fixed before either geometry is given.

What this file proves, in plain words. Take two families `P`, `Q` of 240 unit
vectors in R^8 whose distinct vectors have inner product at most 1/2 (an
"admissible" family; with 240 members, doubling the vectors gives the centres of
240 non-overlapping unit spheres each touching a central unit sphere). Three observations are
compared: (1) the labelled Gram matrix,
the table of all inner products `P i . P j`; (2) the real number `reads P z`,
the soft-maximum reading of the contact graph at inputs `log (z i)`; (3) the
entropy `profile`, the set of pairs `(c, e)` such that a feasible table has column
totals `c` and total entropy at least `e`. The main
theorem `universal` says that one fixed list `z` of positive integers (chosen
before `P` and `Q` are given) makes all three observations agree exactly when
the Gram matrices agree, and that for every admissible `P` the exponent of a
prime attached to each pair `{i, j}` in the integer `output (neighbors P) z` is
the number of common contacts of `i` and `j`.

Idea of the argument. From the repo's classification of the angle
distribution of an optimal code (`optimal_distribution`) every vector has 56
contacts (vectors at inner product 1/2), so the arithmetic packing of
`Bridge.Arithmetic` applies with row size 56 and one prime per unordered pair.
The count of common contacts of two distinct vectors takes the values 0, 1, 12,
27 exactly when their inner product is -1, -1/2, 0, 1/2 (`table`), so the count
determines the inner product (`common_gram`). Equal reads give equal integers
(logarithm is injective on positive numbers), hence equal exponents at every
pair prime, hence equal common-contact counts, hence equal Gram matrices.
Equality of profiles is equivalent to equality of Gram matrices by
`Bridge.Equivalence.profile_iff_gram`.

Route compared with the literature. For the E8 roots, each off-diagonal inner product defines a
class of pairs in an association scheme ([DelsarteGoethalsSeidel1977], Definition 7.2, Theorem 7.4
and Example 8.4). So the number of roots in contact with both members of a pair depends only on
the inner product of that pair. `Observations.Contacts.table` proves the values 0, 1, 12 and 27
for every optimal 240-vector code in dimension eight. The statement that these particular fixed
readings determine the labelled Gram matrix is, as far as the sources consulted show, not
discussed there; we did not find it stated. The sources consulted did not provide a proof of this
fixed prime-packing readout. The proof here recovers the labelled Gram matrix by inverting the
table of common-contact counts. [BannaiSloane1981] concerns uniqueness of the arrangement up to
isometry, and we did not use it.

References.
[BannaiSloane1981] E. Bannai and N. J. A. Sloane, "Uniqueness of Certain
Spherical Codes", Canadian Journal of Mathematics 33(2) (1981) 437-449,
doi:10.4153/CJM-1981-038-7 (publisher page, abstract only).
[DelsarteGoethalsSeidel1977] P. Delsarte, J. M. Goethals and J. J. Seidel, "Spherical codes and
designs", Geometriae Dedicata 6 (1977) 363-388, doi:10.1007/BF03187604 (Section 7 and Example 8.4
read).
-/

/-!
Scope note. [BannaiSloane1981] show (abstract) that the 240-element arrangement
is essentially unique and comes from E8. The theorems here do not use that
result (they use the repo's `optimal_distribution`), and `universal` proves that
equality of the fixed readings is equivalent to equality of the labelled Gram
matrices at the given labels, which uniqueness up to isometry does not give.
-/
noncomputable section
namespace Bridge.Carrier
open Arithmetic Equivalence Geometry Probes Observations.Contacts
  Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Real Finset

/-- Any finite type can be injectively labelled by primes larger than a given `d`: the
set of primes above `d` is infinite, so it contains a copy of every finite index set. -/
theorem assign (T : Type*) [Fintype T] (d : ℕ) :
    ∃ P : T → ℕ, Function.Injective P ∧ ∀ t, (P t).Prime ∧ d < P t := by
  -- the primes greater than d: all primes minus the finitely many numbers up to d
  let S := {p : ℕ | p.Prime} \ Set.Iic d
  have inf : S.Infinite := Nat.infinite_setOf_prime.diff (Set.finite_Iic _)
  -- number the elements of T, then use an injection of the naturals into these primes,
  -- so that different elements receive different primes
  let E : T ↪ ℕ := (Fintype.equivFin T).toEmbedding.trans Fin.valEmbedding
  let f := Set.Infinite.natEmbedding S inf
  refine ⟨fun t => (f (E t)).val,fun i j h => E.injective (f.injective (Subtype.ext h)),?_⟩
  intro t
  have y := (f (E t)).property
  exact ⟨y.1,lt_of_not_ge y.2⟩

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The index set of unordered pairs: ordered pairs `(i, j)` with `i < j`. -/
abbrev Pair (I : Type*) [LinearOrder I] := {x : I × I // x.1 < x.2}

/-- `P` is a family of unit vectors in R^8 (squared length `q = 1`) whose distinct
members have inner product at most `1/2`, i.e. angle at least 60 degrees. -/
def admissible (P : I → Fin 8 → ℝ) :=
  (∀ i, q (P i) = 1) ∧ ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2

/-- The labelled Gram matrix: all inner products `P i . P j`. -/
def gram (P : I → Fin 8 → ℝ) (i j : I) := P i ⬝ᵥ P j

/-- The real-valued reading of the contact graph of `P` at the integer inputs `z`: the
soft-maximum field of the neighbour sets, evaluated at `log (z i)`. -/
def reads (P : I → Fin 8 → ℝ) (z : I → ℕ) :=
  field (neighbors P) (fun i => log (z i))

/-- If two admissible 240-element families have the same number of common contacts for
every pair `i < j`, they have the same Gram matrix. Reason: for distinct vectors the
common-contact count `common` takes the values 0, 1, 12, 27 exactly at inner products
-1, -1/2, 0, 1/2 (`table`), so the count determines the inner product; the diagonal is 1
for both and the matrix is symmetric. -/
theorem common_gram {P Q : I → Fin 8 → ℝ} (hp : admissible P) (hq : admissible Q)
    (size : Fintype.card I = 240)
    (same : ∀ i j, i < j → common P i j = common Q i j) : gram P = gram Q := by
  -- for i < j: compare the four possible rows of the table for P with those for Q;
  -- equal inner products when the rows match, a contradiction between the counts
  -- (0, 1, 12, 27 are distinct) when they do not
  have aux (i j : I) (lt : i < j) : P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := by
    have e := same i j lt
    rcases table P hp.1 hp.2 size i j lt.ne with h|h|h|h <;>
      rcases table Q hq.1 hq.2 size i j lt.ne with k|k|k|k <;>
      first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at e; contradiction)
  -- extend from i < j to all pairs: i < j by `aux`, i = j since both are unit,
  -- i > j by symmetry of the dot product
  funext i j
  rcases lt_trichotomy i j with lt|eq|gt
  · exact aux i j lt
  · subst j; exact (hp.1 i).trans (hq.1 i).symm
  · rw [gram,gram,dotProduct_comm (P i),dotProduct_comm (Q i)]
    exact aux j i gt

/-- All unordered pairs, one aggregate integer, no fitted coordinates.

For any 240-element index set there are primes `p t > 56` (one per unordered pair `t`)
and positive integers `z`, fixed before any geometry is given, such that for every
admissible `P`: (a) the exponent of `p t` in `output (neighbors P) z` is the number of
common contacts of the two vectors of `t`; and for any admissible `P`, `Q`: (b) the real
readings of `P` and `Q` at `z` are equal iff their Gram matrices are equal, and (c)
that holds iff their entropy profiles are equal. -/
theorem universal (size : Fintype.card I = 240) :
    ∃ (p : Pair I → ℕ) (z : I → ℕ), Function.Injective p ∧
      (∀ t, (p t).Prime ∧ 56 < p t) ∧ (∀ i, 0 < z i) ∧
      (∀ P : I → Fin 8 → ℝ, admissible P → ∀ t : Pair I,
        padicValNat (p t) (output (neighbors P) z) = common P t.val.1 t.val.2) ∧
      (∀ P Q : I → Fin 8 → ℝ, admissible P → admissible Q →
        (reads P z = reads Q z ↔ gram P = gram Q) ∧
        (reads P z = reads Q z ↔ profile (neighbors P) = profile (neighbors Q))) := by
  -- one prime above 56 for each unordered pair, then the packed integer vector z
  -- for rows of size 56 (the number of contacts of any vector)
  obtain ⟨p,inj,pf⟩ := assign (Pair I) 56
  obtain ⟨z,zp,pk⟩ := pack (J := I) (show 0 < 56 by decide)
    (fun t : Pair I => t.val.1) (fun t => t.val.2) p (fun t => (pf t).1)
    (fun t => lt_trans (by decide : 2 < 56) (pf t).2) (fun t => (pf t).2) inj
  have pos : ∀ i, 0 < z i := fun i => (zp i).1
  -- every vector of an admissible 240-family has exactly 56 contacts
  have deg (P : I → Fin 8 → ℝ) (h : admissible P) (i : I) : (neighbors P i).card = 56 :=
    (optimal_distribution P h.1 h.2 size i).2.2.2
  -- part (a): the shared-row count of the neighbour rows is the common-contact count
  have val (P : I → Fin 8 → ℝ) (h : admissible P) (t : Pair I) :
      padicValNat (p t) (output (neighbors P) z) = common P t.val.1 t.val.2 :=
    (pk _ (deg P h) t).trans (shared_contact P _ _)
  refine ⟨p,z,inj,pf,pos,val,?_⟩
  intro P Q hp hq
  -- every neighbour row is nonempty (56 members) and the output is a positive integer
  have live (A : I → Fin 8 → ℝ) (ha : admissible A) (i : I) :
      (neighbors A i).Nonempty := card_pos.mp (by rw [deg A ha]; decide)
  have nzero (A : I → Fin 8 → ℝ) (ha : admissible A) :
      0 < (output (neighbors A) z : ℝ) := Nat.cast_pos.mpr
    (prod_pos fun i _ => sum_pos (fun k _ => pos k) (live A ha i))
  have g : reads P z = reads Q z ↔ gram P = gram Q := by
    constructor
    · intro e
      -- equal reads mean equal logarithms of the two integers (`real_reading`)
      rw [reads,reads,← real_reading _ (live P hp) _ pos,← real_reading _ (live Q hq) _ pos] at e
      -- the logarithm is injective on positive numbers, so the integers are equal
      have eq : output (neighbors P) z = output (neighbors Q) z :=
        Nat.cast_injective (R := ℝ) (log_injOn_pos (nzero P hp) (nzero Q hq) e)
      -- equal integers have equal exponents at every pair prime: equal
      -- common-contact counts, hence equal Gram matrices (`common_gram`)
      apply common_gram hp hq size
      intro i j lt
      let t : Pair I := ⟨(i,j),lt⟩
      exact (val P hp t).symm.trans ((congrArg (padicValNat (p t)) eq).trans (val Q hq t))
    · intro e
      -- equal Gram matrices give the same contact sets (contact = inner product 1/2),
      -- hence the same reading
      have geom (i j : I) : P i ⬝ᵥ P j = Q i ⬝ᵥ Q j := congrFun (congrFun e i) j
      have same : neighbors P = neighbors Q := by funext i; ext j; simp [neighbors,geom]
      rw [reads,reads,same]
  -- parts (b) and (c): compose the reading-to-Gram equivalence with the Gram-to-profile
  -- equivalence of `profile_iff_gram`
  refine ⟨g,g.trans ?_⟩
  rw [profile_iff_gram P Q hp.1 hq.1 hp.2 hq.2 size]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext fun i => funext (h i)⟩

end Bridge.Carrier
