import Bridge.Carrier
import Bridge.Resolution

/-! A local collision need not be a global ambiguity. A single arbitrary
deterministic recoding of all off-diagonal entries is used throughout.
The change at 2 and 13 is intrinsic to the two-step contact counts.

What this file proves, in plain words. Let `P` be an admissible family of 240
unit vectors in R^8 (inner products of distinct vectors at most 1/2). For two
distinct vectors the number `common P i j` of vectors touching both takes one
of the four values 0, 1, 12, 27, according as the inner product is -1, -1/2,
0, 1/2 (the repo's `table`). Now suppose we may only see a coarsened version
`f (common P i j)` of each count, for some fixed recoding `f` of the natural
numbers. The main theorem `classification` says: the coarsened data determine
the whole labelled Gram matrix among admissible families exactly when
`f 1 != f 27`, that is, when the recoding still tells the inner product -1/2
from +1/2. Special cases: the residue `n % m` works iff `m` does not divide 26
(`modulus`), so a prime modulus works iff it is not 2 or 13 (`good_primes`);
the exponent `padicValNat p` of a prime works iff `p = 3` (`valuations`); and
the single bit "3 divides n" already works (`one_bit`). `from_probes` transfers
the result to the calibrated real-valued probe readings of `Bridge.Resolution`.

Idea of the argument. Sufficiency: if `f 1 != f 27`, choose code `27` (level
`t = 1/2`) unless `f 12 = f 27`, in which case choose code `1` (level `t = -1/2`).
The pairs whose recoded count equals the recoded chosen code are then the edges at
inner product `t`, together with the antipodal pairs if `f 0` equals that recoded
code (`selected`). The antipode of `i` is then the unique `j`
whose edge neighbourhood is disjoint from that of `i` (`antipode_criterion`),
so edges determine the antipode relation and the level-`t` relation
(`recover_level`), and from these all common-contact counts and the Gram
matrix (`restore`). Necessity: if `f 1 = f 27`, swapping a vector with its
antipode keeps every recoded count and every square of an inner product, but
changes the sign of some inner products (`swap_failure`, `blind`).

Route compared with the literature. The classification of which recodings of the two-step contact
counts determine the Gram matrix: the sources consulted did not provide a statement or proof of
this exact classification, and we read no published proof to compare the route with. For the E8
roots, each off-diagonal inner product defines a class of pairs in an association scheme
([DelsarteGoethalsSeidel1977], Definition 7.2, Theorem 7.4 and Example 8.4). So the number of
roots in contact with both members of a pair depends only on the inner product of that pair.
`Observations.Contacts.table` proves the values 0, 1, 12 and 27 for every optimal 240-vector code
in dimension eight.

References.
[DelsarteGoethalsSeidel1977] P. Delsarte, J. M. Goethals and J. J. Seidel, "Spherical codes and
designs", Geometriae Dedicata 6 (1977) 363-388, doi:10.1007/BF03187604 (Section 7 and Example 8.4
read).
-/
noncomputable section
namespace Bridge.Coarse
open Bridge.Carrier Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset

variable {I T : Type*} [Fintype I]
/-- A family of vectors in R^8 indexed by `I`. -/
abbrev Code (I : Type*) := I → Fin 8 → ℝ

/-- `P` and `Q` look the same through the recoding `f`: for every pair of distinct
indices the recoded common-contact counts agree. -/
def agrees (f : ℕ → T) (P Q : Code I) :=
  ∀ i j, i ≠ j → f (common P i j) = f (common Q i j)

/-- Through the recoding `f`, `P` is globally unambiguous: every admissible `Q` that looks
the same as `P` has the same labelled Gram matrix. -/
def completeAt (P : Code I) (f : ℕ → T) :=
  ∀ Q : Code I, admissible Q → agrees f P Q → Carrier.gram P = Carrier.gram Q

/-- The level-`t` edge relation: `i` and `j` have inner product `t`, or (when the flag
`extra` holds) their inner product is -1. For unit vectors the second clause is the
antipodal pairs; the flag lets the recoded data decide whether they count as edges. -/
def edge (P : Code I) (t : ℝ) (extra : Prop) (i j : I) :=
  P i ⬝ᵥ P j = t ∨ (P i ⬝ᵥ P j = -1 ∧ extra)

variable {P Q : Code I} (hp : admissible P) (hq : admissible Q)
  (size : Fintype.card I = 240)

include hp in
omit [Fintype I] in
/-- For unit vectors, inner product -1 holds exactly when `P j = -P i`. If the product is
-1 then `|P i + P j|^2 = 1 + 1 - 2 = 0`, so the sum is the zero vector; the converse is
a direct computation. -/
theorem opposite (i j : I) : P i ⬝ᵥ P j = -1 ↔ P j = -P i := by
  have self (k : I) : P k ⬝ᵥ P k = 1 := hp.1 k
  constructor
  · intro r
    apply eq_neg_of_add_eq_zero_left
    apply (q_zero _).mp
    rw [q,add_dotProduct,dotProduct_add,dotProduct_add,self,self,dotProduct_comm (P j) (P i),r]
    norm_num
  · intro e
    rw [e,dotProduct_neg,self]

include hp size in
/-- In an admissible family of 240 vectors, two distinct vectors that are not antipodal have
a common contact: some `k` with inner product 1/2 with both. The count `common` is then 1,
12 or 27, hence positive (it is 0 only at inner product -1, by `table`). -/
theorem positive_meeting (i j : I) (ne : i ≠ j) (bad : P j ≠ -P i) :
    ∃ k, P i ⬝ᵥ P k = 1/2 ∧ P j ⬝ᵥ P k = 1/2 := by
  -- the common-contact count is positive: of the four rows of `table`, the row with
  -- inner product -1 is excluded by `bad` (`opposite`), the others have counts 1, 12, 27
  have pos : 0 < common P i j := by
    rcases table P hp.1 hp.2 size i j ne with z|z|z|z
    · exact (bad ((opposite hp i j).mp z.1)).elim
    all_goals rw [z.2]; decide
  -- a positive count means a witness `k`
  obtain ⟨k,hk⟩ := card_pos.mp pos
  exact ⟨k,(mem_filter.mp hk).2⟩

include hp size in
/-- In an admissible family of 240 vectors, for distinct `i`, `j` and `t = 1/2` or `t = -1/2`
(with any flag `extra`): `j` is the antipode of `i` iff no `k` is joined by an edge to both
`i` and `j`. The edge relation alone therefore identifies antipodes. -/
theorem antipode_criterion {t : ℝ} (ht : t = 1/2 ∨ t = -1/2)
    (extra : Prop) (i j : I) (ne : i ≠ j) :
    P j = -P i ↔ ¬ ∃ k, edge P t extra i k ∧ edge P t extra j k := by
  constructor
  -- if P j = -P i then a common edge-neighbour k would give inner products x (with i)
  -- and -x (with j), each equal to t or to -1; for t = +-1/2 no real x does this
  · rintro e ⟨k,hi,hj⟩
    unfold edge at hi hj
    rw [e,neg_dotProduct] at hj
    rcases ht with rfl|rfl <;> rcases hi with a|⟨a,_⟩ <;>
      rcases hj with b|⟨b,_⟩ <;> linarith
  -- conversely, if P j is not the antipode, `positive_meeting` gives a common contact k
  -- (inner product 1/2 with both)
  · intro no
    by_contra bad
    obtain ⟨k,ik,jk⟩ := positive_meeting hp size i j ne bad
    apply no
    rcases ht with rfl|rfl
    -- t = 1/2: k itself is a common edge-neighbour
    · exact ⟨k,.inl ik,.inl jk⟩
    -- t = -1/2: take the antipode l of k, which has inner product -1/2 with both
    · obtain ⟨l,hl⟩ := optimal_antipodal P hp.1 hp.2 size k
      exact ⟨l,.inl (by rw [← hl,dotProduct_neg,ik];ring),
        .inl (by rw [← hl,dotProduct_neg,jk];ring)⟩

include hp hq size in
/-- If two admissible families of 240 vectors have the same level-`t` edges (for `t = +-1/2`,
same flag), then they have the same antipode relation and the same relation "inner product
equals `t`". -/
theorem recover_level {t : ℝ} (ht : t = 1/2 ∨ t = -1/2) {extra : Prop}
    (same : ∀ i j, edge P t extra i j ↔ edge Q t extra i j) :
    (∀ i j, P j = -P i ↔ Q j = -Q i) ∧
    (∀ i j, P i ⬝ᵥ P j = t ↔ Q i ⬝ᵥ Q j = t) := by
  -- antipodes agree: for i = j both sides are false (inner product 1, not -1);
  -- for i != j use `antipode_criterion` on each side and the equality of edges
  have flip (i j : I) : P j = -P i ↔ Q j = -Q i := by
    by_cases ij : i = j
    · subst j
      have p : P i ⬝ᵥ P i = 1 := hp.1 i
      have q' : Q i ⬝ᵥ Q i = 1 := hq.1 i
      norm_num [← opposite hp,← opposite hq,p,q']
    rw [antipode_criterion hp size ht extra i j ij,antipode_criterion hq size ht extra i j ij]
    simp only [same]
  refine ⟨flip,fun i j => ?_⟩
  -- inner product -1 is also the same for P and Q (it means antipodal)
  have op : P i ⬝ᵥ P j = -1 ↔ Q i ⬝ᵥ Q j = -1 := by
    rw [opposite hp,opposite hq,flip]
  -- if the product is -1, it is not t (t is +-1/2) on either side; otherwise the
  -- "-1" clause of the edge is false and the edge statement is exactly "product = t"
  by_cases a : P i ⬝ᵥ P j = -1
  · rcases ht with rfl|rfl <;> norm_num [a,op.mp a]
  simpa only [edge,iff_false_intro a,iff_false_intro (mt op.mpr a),false_and,or_false]
    using same i j

include hp hq size in
/-- If two admissible families of 240 vectors have the same level-`t` edges (`t = +-1/2`,
same flag), their labelled Gram matrices are equal. From `recover_level` we get the same
inner-product-1/2 relation (for
`t = -1/2` by passing to the antipode), hence the same common-contact counts, and `table`
turns counts back into inner products. -/
theorem restore {t : ℝ} (ht : t = 1/2 ∨ t = -1/2) {extra : Prop}
    (same : ∀ i j, edge P t extra i j ↔ edge Q t extra i j) : Carrier.gram P = Carrier.gram Q := by
  obtain ⟨flip,level⟩ := recover_level hp hq size ht same
  -- the relation "inner product 1/2" agrees: immediate for t = 1/2; for t = -1/2
  -- replace i by its antipode k (inner product with j flips sign), where the level
  -- relation applies, using that the antipode relation is the same for P and Q
  have pos (i j : I) : P i ⬝ᵥ P j = 1/2 ↔ Q i ⬝ᵥ Q j = 1/2 := by
    rcases ht with rfl|rfl
    · exact level i j
    · obtain ⟨k,hk⟩ := optimal_antipodal P hp.1 hp.2 size i
      have z := level k j
      rw [← hk, (flip i k).mp hk.symm,neg_dotProduct,neg_dotProduct] at z
      constructor <;> intro h
      · have w := z.mp (by linarith)
        linarith
      · have w := z.mpr (by linarith)
        linarith
  -- the common-contact counts are cardinalities of sets defined by that relation
  have counts (i j : I) : common P i j = common Q i j := by
    unfold common
    congr 1
    ext k
    simp only [mem_filter,pos]
  -- diagonal entries are 1; off the diagonal the counts and `table` give the product
  funext i j
  by_cases ij : i = j
  · subst j
    exact (hp.1 i).trans (hq.1 i).symm
  have e := counts i j
  unfold Carrier.gram
  rcases table P hp.1 hp.2 size i j ij with h|h|h|h <;>
    rcases table Q hq.1 hq.2 size i j ij with k|k|k|k <;>
    first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at e; contradiction)

include hp size in
/-- For an admissible family of 240 vectors, a recoding `f` with `f 1 != f 27` and
`f 12 != f b`, and `(t, b)` equal to `(1/2, 27)` or `(-1/2, 1)`: for distinct `i`, `j`,
`f (common P i j) = f b` holds exactly for the pairs with inner product `t`, plus the
antipodal pairs when `f 0 = f b`. By `table`, counts 0, 1, 12, 27 belong to inner products
-1, -1/2, 0, 1/2; the conditions on `f` rule out count 12, and the unchosen one of the counts 1, 27, from
matching `f b`. Count 0 also matches precisely when `f 0 = f b`.
The edge relation `edge P t (f 0 = f b)` is false on the diagonal, and the right side
carries the conjunct `i != j`, so the equivalence also holds there. -/
theorem selected (f : ℕ → T) (sep : f 1 ≠ f 27) {t : ℝ} {b : ℕ}
    (choose : (t = 1/2 ∧ b = 27) ∨ (t = -1/2 ∧ b = 1))
    (nz : f 12 ≠ f b) (i j : I) :
    edge P t (f 0 = f b) i j ↔ i ≠ j ∧ f (common P i j) = f b := by
  by_cases ij : i = j
  · subst j
    have e : P i ⬝ᵥ P i = 1 := hp.1 i
    rcases choose with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [edge,e]
  rw [and_iff_right ij]
  -- case on the four rows of `table` and on the two choices of (t, b), then compare
  -- the codes: f 1 != f 27 and f 12 != f b settle the non-antipodal rows
  rcases table P hp.1 hp.2 size i j ij with h|h|h|h <;>
    rw [edge,h.1,h.2] <;>
    rcases choose with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [nz,sep,Ne.symm sep]

include hp size in
/-- Sufficiency half of the classification: for an admissible family `P` of 240 vectors, if
the recoding `f` still separates the codes 1 and 27, then `P` is globally unambiguous through
`f`. Choose `(t, b)` so that
`f 12 != f b` (if `f 12 = f 27` use `(-1/2, 1)`, since then `f 12 != f 1`); then the
recoded data determine the level-`t` edges (`selected`), and `restore` finishes. -/
theorem sufficient (f : ℕ → T) (sep : f 1 ≠ f 27) : completeAt P f := by
  classical
  intro Q hq eq
  obtain ⟨t,b,choose,nz⟩ :
      ∃ (t : ℝ) (b : ℕ), ((t = 1/2 ∧ b = 27) ∨ (t = -1/2 ∧ b = 1)) ∧ f 12 ≠ f b := by
    by_cases e : f 12 = f 27
    · exact ⟨-1/2,1,.inr ⟨rfl,rfl⟩,fun h => sep (h.symm.trans e)⟩
    · exact ⟨1/2,27,.inl ⟨rfl,rfl⟩,e⟩
  -- the level-t edges of P and Q coincide, since both are described by the recoded
  -- counts, which agree off the diagonal (`eq`)
  exact restore hp hq size (Or.imp And.left And.left choose) (extra := f 0 = f b)
    (fun i j => by
      rw [selected hp size f sep choose nz,selected hq size f sep choose nz]
      by_cases e : i = j
      · simp [e]
      rw [eq i j e])

include hp hq size in
/-- For two admissible families of 240 vectors with equal squared inner products, a recoding
`f` that merges the codes 1 and 27 makes `P` and `Q` look the same. By `table` the count is 0, 1,
12, 27 for inner
product -1, -1/2, 0, 1/2; equal squares leave only the swap of -1/2 and 1/2 (counts 1 and
27), which `f` cannot see. -/
theorem blind (f : ℕ → T) (loss : f 1 = f 27)
    (squares : ∀ i j, (P i ⬝ᵥ P j)^2 = (Q i ⬝ᵥ Q j)^2) : agrees f P Q := by
  intro i j ij
  have e := squares i j
  -- compare the four table rows for P and for Q: unequal squares are contradictions,
  -- the remaining mismatch (-1/2 against 1/2) is absorbed by `loss`
  rcases table P hp.1 hp.2 size i j ij with a|a|a|a <;>
    rcases table Q hq.1 hq.2 size i j ij with b|b|b|b <;>
    rw [a.1,b.1] at e <;> (try norm_num at e) <;> norm_num [a.2,b.2,loss]

include hp size in
/-- For an admissible family `P` of 240 vectors and a recoding `f` that merges the codes 1
and 27, there is a relabelling `P o sigma` of `P` (swap one vector with its antipode)
that is again admissible and looks the same through `f`, but has a
different Gram matrix. So `P` is not globally unambiguous through `f`. -/
theorem swap_failure (f : ℕ → T) (loss : f 1 = f 27) :
    ∃ σ : Equiv.Perm I, admissible (P ∘ σ) ∧ agrees f P (P ∘ σ) ∧
      Carrier.gram P ≠ Carrier.gram (P ∘ σ) := by
  classical
  -- pick a vector i and its antipode j, and swap them
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j,hj⟩ := optimal_antipodal P hp.1 hp.2 size i
  let σ := Equiv.swap i j
  -- the swapped family is admissible: it is the same set of vectors
  have ok : admissible (P ∘ σ) :=
    ⟨fun x => hp.1 (σ x),fun x y xy => hp.2 _ _ (σ.injective.ne xy)⟩
  refine ⟨σ,ok,blind hp ok size f loss ?_,?_⟩
  -- squares of inner products are unchanged: each vector of P o sigma is plus or minus
  -- the corresponding vector of P (only positions i and j changed, by a sign), and a sign
  -- flip does not change the square of an inner product
  · have signs (a : I) : (P ∘ σ) a = P a ∨ (P ∘ σ) a = -P a := by
      by_cases ai : a = i
      · subst a
        exact Or.inr (by simp [σ,hj])
      by_cases aj : a = j
      · subst a
        exact Or.inr (by simp [σ,← hj])
      exact Or.inl (by simp [σ,Equiv.swap_apply_of_ne_of_ne ai aj])
    intro x y
    rcases signs x with a|a <;> rcases signs y with b|b <;>
      rw [a,b] <;> simp [dotProduct_neg,neg_dotProduct]
  -- the Gram matrices differ: take a contact k of i (inner product 1/2, one of 56). It is
  -- neither i nor its antipode j. In P o sigma the entry (i, k) is the inner product of
  -- P j = -P i with P k, which is -1/2, not 1/2
  · have cnt := (optimal_distribution P hp.1 hp.2 size i).2.2.2
    unfold Kissing.multiplicity at cnt
    obtain ⟨k,hk⟩ := card_pos.mp (cnt ▸ (by decide : 0 < 56) :
      0 < (univ.filter fun k => P i ⬝ᵥ P k = 1/2).card)
    have v := (mem_filter.mp hk).2
    have u : P i ⬝ᵥ P i = 1 := hp.1 i
    have ki : k ≠ i := fun e => by rw [e,u] at v; norm_num at v
    have kj : k ≠ j := fun e => by rw [e,← hj,dotProduct_neg,u] at v; norm_num at v
    intro equal
    have z := congrFun (congrFun equal i) k
    norm_num [Carrier.gram,σ,Equiv.swap_apply_of_ne_of_ne ki kj,← hj,neg_dotProduct,v] at z

include hp size

/-- An arbitrary fixed recoding is sufficient exactly when the signed half
angles still have distinct codes. Nothing is required of the other two.

For an admissible family `P` of 240 vectors and any recoding `f` of the natural numbers:
`P` is globally unambiguous through `f` iff `f 1 != f 27`. The codes 1 and 27 are the
common-contact counts of inner products -1/2 and +1/2. Sufficiency is `sufficient`;
for necessity, if `f 1 = f 27` then `swap_failure` gives an admissible family with the
same recoded data and a different Gram matrix. -/
theorem classification (f : ℕ → T) : completeAt P f ↔ f 1 ≠ f 27 := by
  refine ⟨fun ok e => ?_, sufficient hp size f⟩
  obtain ⟨σ,adm,agree,bad⟩ := swap_failure hp size f e
  exact bad (ok (P ∘ σ) adm agree)

/-- For an admissible family of 240 vectors, reduction modulo `m` determines the Gram matrix
iff `m` does not divide 26. Indeed `1` and `27` have the same residue modulo `m` iff `m`
divides `27 - 1 = 26`. (For `m = 0`, Lean's `n % 0 = n`, so nothing is lost and `0` does
not divide 26.) -/
theorem modulus (m : ℕ) : completeAt P (fun n => n % m) ↔ ¬ m ∣ 26 := by
  rw [classification hp size]
  exact not_congr (Nat.modEq_iff_dvd' (n := m) (by decide : 1 ≤ 27))

/-- For an admissible family of 240 vectors and a prime modulus `p`, the residue works iff
`p` is neither 2 nor 13, the prime divisors of 26 = 2 * 13. -/
theorem good_primes {p : ℕ} (pp : p.Prime) :
    completeAt P (fun n => n % p) ↔ p ≠ 2 ∧ p ≠ 13 := by
  rw [modulus hp size,show 26 = 2*13 by rfl,pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 13),not_or]

/-- For an admissible family of 240 vectors, the exponent of a prime `p` (p-adic valuation)
works iff `p = 3`. The valuation of 1 is 0, and the valuation of 27 = 3^3 is nonzero only for `p =
3`, where it is 3. -/
theorem valuations {p : ℕ} (pp : p.Prime) :
    completeAt P (padicValNat p) ↔ p = 3 := by
  rw [classification hp size,padicValNat.one]
  constructor
  -- if p is not 3, then p does not divide 27 = 3*3*3, so the valuation of 27 is 0,
  -- equal to that of 1
  · intro diff
    by_contra ne
    have bad : ¬ p ∣ 3 := mt (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)).mp ne
    have miss : ¬ p ∣ 27 := by
      rw [show 27 = 3*3*3 by rfl,pp.dvd_mul,pp.dvd_mul]
      simp [bad]
    exact diff (padicValNat.eq_zero_of_not_dvd miss).symm
  -- if p = 3, the valuation of 27 = 3^3 is 3, different from 0
  · rintro rfl
    letI : Fact (Nat.Prime 3) := ⟨pp⟩
    rw [show 27 = 3^3 by rfl,padicValNat.prime_pow]
    decide

/-- For an admissible family of 240 vectors, one bit per pair suffices: the recoding "does 3
divide n" separates 1 (no) from 27 (yes). -/
theorem one_bit : completeAt P (fun n => decide (3 ∣ n)) := by
  rw [classification hp size]
  decide

/-- The result for real-valued probe readings. For an admissible family of 240 vectors, any
recoding `f` of the reals and any calibration parameter `t > 1` (the probe strengths are
`56*t` and `56*(t^2-1)`, read at unit temperature), the calibrated reading
`calibrated P i j t` (the contact score divided by `log t`) equals the common-contact count,
so the coarsened probe data determine the Gram matrix iff `f 1 != f 27`. This is
`classification` applied to `n -> f n`. -/
theorem from_probes [DecidableEq I] (f : ℝ → T) {t : ℝ} (ht : 1 < t) :
    (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → f (Bridge.Resolution.calibrated P i j t) =
        f (Bridge.Resolution.calibrated Q i j t)) → Carrier.gram P = Carrier.gram Q)
      ↔ f 1 ≠ f 27 := by
  -- for every admissible R, the calibrated score is the common-contact count (as a real)
  have cal (R : Code I) (hr : admissible R) (i j : I) :
      Bridge.Resolution.calibrated R i j t = (common R i j : ℝ) := by
    rw [Bridge.Resolution.calibrated,Geometry.contact_score R hr.1 hr.2 size i j ht,
      mul_div_cancel_right₀ _ (Real.log_pos ht).ne']
  -- apply the classification to the recoding n -> f n of the natural numbers
  have z := classification hp size (fun n => f (n : ℝ))
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at z
  rw [← z]
  exact ⟨fun h Q hq' e => h Q hq' (fun i j ne => by rw [cal P hp,cal Q hq']; exact e i j ne),
    fun h Q hq' e => h Q hq' (fun i j ne => by simpa only [cal P hp,cal Q hq'] using e i j ne)⟩

end Bridge.Coarse
