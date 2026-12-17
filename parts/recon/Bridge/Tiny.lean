import Bridge.Coarse

/-! An integer probe whose logarithm gives one raw GK reading per pair when the baseline is positive.
At `w = a = b = 1`, the bits recording residue 2 modulo 5 on all distinct pairs determine the
labelled Gram matrix. Every positive modulus below 5 fails for every choice of a common natural
baseline and two fixed natural boosts. -/
/-!
What this file proves, in plain words. `output` multiplies the row sums of a natural-number
weight assignment. The pair probe uses baseline `w` and boosts `a` and `b`. When `w > 0`,
its weights and contact-row sums are positive, so the logarithm of the product is the sum of
the temperature-1 row readings at the log weights (`logarithm`). Put a baseline weight `w`
on each of the 240 vectors, add `a` at `i` and `b` at `j`, sum the weights over the contacts
of each vector, and multiply the sums into one natural number `probe P w a b i j`. For an
admissible family `P` of 240 vectors, with `c = common P i j`, it equals `(56w)^(128+c)
(56w+a)^(56-c) (56w+b)^(56-c) (56w+a+b)^c` (`count_product`). For fixed `w, a, b`, agreement
of the recoded readings `f (probe ...)` on all distinct pairs identifies the labelled Gram
matrix among admissible families of 240 vectors exactly when `f (formula w a b 1) != f
(formula w a b 27)` (`processed`). At `w = a = b = 1`, the residue-2 bit records whether a
distinct pair has inner product -1/2 (`residue`). The set of all these bits determines the
labelled Gram matrix (`bit`, `bit_iff`), because it separates the counts 1 and 27
(`processed`). Equality of the bits is also equivalent to equality of the entropy profiles
(`bit_iff_entropy`), and a permutation preserves the bits exactly when it preserves every
inner product (`symmetry`). No positive modulus below 5 works for any `w, a, b`
(`no_smaller`).

Idea of the argument. Row `k` has the sum `56w`, `56w+a`, `56w+b` or `56w+a+b` according as
`i` and `j` are in its contact set. With `c` common contacts of `i` and `j`, the number of
rows of the four kinds is `128+c`, `56-c`, `56-c`, `c` (inclusion-exclusion from 56 contacts
each and 240 vectors in all). That gives the product formula. Then `processed` is the
classification of `Bridge.Coarse` for the recoding `n -> f (formula w a b n)`. Modulo 5 the
numbers 56, 57, 58 are 1, 2, 3, so the formula at `w = a = b = 1` reduces to `2^(112-2c) *
3^c`. Both 2 and 3 have fourth power 1 modulo 5, so reducing the exponents modulo 4 gives
the residues 1, 2, 1, 3 for `c = 0, 1, 12, 27`: only `c = 1` (inner product -1/2) gives
residue 2. For moduli 1, 2, 4, which divide 56, every value is 0. For modulus 3, `n^27 = n`
modulo 3, so the values at `c = 1` and `c = 27` agree.

Route compared with the literature. We did not find the integer probe or the modulus-5
threshold stated in the sources consulted, and we cite no source for them.
-/
noncomputable section
namespace Bridge.Tiny
open Bridge.Coarse Bridge.Carrier Bridge.Arithmetic Observations.Contacts
  Synergetics.RationalTrig.Kissing Finset
variable {I T : Type*} [Fintype I] [DecidableEq I]
  {P : Code I} (hp : admissible P) (size : Fintype.card I = 240)

/-- The natural-number inputs: baseline `w`, plus `a` at position `i`, plus `b` at position `j`. -/
def weights (i j : I) (w a b : ℕ) (k : I) : ℕ :=
  w + (if k = i then a else 0) + (if k = j then b else 0)

/-- The closed form of the integer probe, as a function of the number `c` of common
contacts: `(56w)^(128+c) (56w+a)^(56-c) (56w+b)^(56-c) (56w+a+b)^c`. -/
def formula (w a b c : ℕ) : ℕ :=
  (56*w)^(128+c) * (56*w+a)^(56-c) * (56*w+b)^(56-c) * (56*w+a+b)^c

/-- The integer probe of the pair `(i, j)`: the product over all indices `k` of the sum of the weights
over the contact set of `k`. -/
def probe (P : Code I) (w a b : ℕ) (i j : I) : ℕ :=
  output (neighbors P) (weights i j w a b)

include hp size

/-- For `w > 0`, the logarithm of the integer probe is the soft-maximum reading `field` of the
contact sets at the inputs `log (weights ...)`. This is `real_reading`; it needs every contact
set nonempty (each has 56 members) and every weight positive (`w > 0`). -/
theorem logarithm (i j : I) {w : ℕ} (pos : 0 < w) (a b : ℕ) :
    Real.log (probe P w a b i j) =
      Equivalence.field (neighbors P) (fun k => Real.log (weights i j w a b k)) := by
  apply real_reading
  -- each contact set is nonempty: it has 56 members
  · intro k
    exact card_pos.mp (by change 0 < Synergetics.RationalTrig.Kissing.multiplicity P k (1/2)
                          rw [(optimal_distribution P hp.1 hp.2 size k).2.2.2]; decide)
  -- each weight `w + a [k = i] + b [k = j]` is positive since `w > 0`
  · intro k
    unfold weights
    omega

/-- The integer probe equals `formula w a b (common P i j)`, for every `w, a, b`. Split the 240
vectors `k` by whether `i` and `j` are in contact with `k`: the row sum is `56w`, `56w+a`,
`56w+b` or `56w+a+b`, and the four kinds have `128+c`, `56-c`, `56-c`, `c` members, where `c`
is the number of vectors in contact with both. -/
theorem count_product (i j : I) (w a b : ℕ) :
    probe P w a b i j = formula w a b (common P i j) := by
  -- `A k` says `i` is in contact with `k`, `B k` says the same for `j`; `C R` counts the `k` with `R`
  let A := fun k => P i ⬝ᵥ P k = 1/2
  let B := fun k => P j ⬝ᵥ P k = 1/2
  let C (R : I → Prop) [DecidablePred R] := (univ.filter R).card
  -- `i` and `j` each have 56 contacts
  have ca : C A = 56 := (optimal_distribution P hp.1 hp.2 size i).2.2.2
  have cb : C B = 56 := (optimal_distribution P hp.1 hp.2 size j).2.2.2
  -- by definition the number with both is `common`
  have cc : C (fun k => A k ∧ B k) = common P i j := rfl
  -- a set splits into the part satisfying `S` and the part not: the two sizes add up
  have split (R S : I → Prop) [DecidablePred R] [DecidablePred S] :
      C (fun k => R k ∧ S k) + C (fun k => R k ∧ ¬ S k) = C R := by
    simpa only [C,filter_filter] using filter_card_add_filter_neg_card_eq_card (s := univ.filter R) S
  -- apply the split to `A` against `B` and to `B` against `A`
  have ca' := split A B
  have cb' := split B A
  have rev : C (fun k => B k ∧ A k) = C (fun k => A k ∧ B k) := by
    simp only [C,and_comm]
  have rev' : C (fun k => B k ∧ ¬ A k) = C (fun k => ¬ A k ∧ B k) := by
    simp only [C,and_comm]
  have cn := split (fun k => ¬ A k) B
  -- `A` or not `A` covers all 240 vectors
  have all' : C A + C (fun k => ¬ A k) = 240 :=
    (filter_card_add_filter_neg_card_eq_card (s := univ) A).trans (card_univ.trans size)
  -- the neither-mark category has `240 - 56 - 56 + c = 128 + c` members; each one-mark category has
  -- `56 - c` (`omega`)
  have c00 : C (fun k => ¬ A k ∧ ¬ B k) = 128 + common P i j := by omega
  have c01 : C (fun k => ¬ A k ∧ B k) = 56 - common P i j := by omega
  have c10 : C (fun k => A k ∧ ¬ B k) = 56 - common P i j := by omega
  -- the sum of weights over the contact set of `k` is `56w`, plus `a` if `i` is there, plus `b`
  -- if `j` is there; written as a product of four factors that are 1 except for the right kind
  have localrow (k : I) : ∑ l ∈ neighbors P k, weights i j w a b l =
      (if ¬ A k ∧ ¬ B k then 56*w else 1) *
      (if A k ∧ ¬ B k then 56*w+a else 1) *
      (if ¬ A k ∧ B k then 56*w+b else 1) *
      (if A k ∧ B k then 56*w+a+b else 1) := by
    have e : (neighbors P k).card = 56 := (optimal_distribution P hp.1 hp.2 size k).2.2.2
    have u : i ∈ neighbors P k ↔ A k := by simp [neighbors,A,dotProduct_comm (P k) (P i)]
    have v : j ∈ neighbors P k ↔ B k := by simp [neighbors,B,dotProduct_comm (P k) (P j)]
    simp only [weights,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',e,u,v]
    by_cases ai : A k <;> by_cases bj : B k <;> simp [ai,bj]
  -- multiply over `k`: each of the four factors is raised to the number of `k` of that kind
  simp only [probe,output,localrow,prod_mul_distrib,← prod_filter,prod_const,formula]
  unfold C at c00 c01 c10 cc
  rw [c00,c10,c01,cc,mul_pow]

/-- For fixed `w, a, b` and a recoding `f`: every admissible `Q` whose recoded probes agree with
those of `P` off the diagonal has the same Gram matrix as `P`, iff
`f (formula w a b 1) != f (formula w a b 27)`. By `count_product` the probe is
`formula w a b (common ...)`, so this is the classification of `Bridge.Coarse`
(`f 1 != f 27` for counts) applied to the recoding `n -> f (formula w a b n)`. -/
theorem processed (w a b : ℕ) (f : ℕ → T) :
    (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → f (probe P w a b i j) = f (probe Q w a b i j)) →
        Carrier.gram P = Carrier.gram Q) ↔
    f (formula w a b 1) ≠ f (formula w a b 27) := by
  -- restate the right side as global unambiguity for the recoding `n -> f (formula n)`
  rw [← classification hp size (fun n => f (formula w a b n))]
  -- the two sides differ only by rewriting the probe as `formula` of the count (`count_product`),
  -- in both directions
  constructor
  · intro h Q hq e
    apply h Q hq
    intro i j ne
    rw [count_product hp size,count_product hq size]
    exact e i j ne
  · intro h Q hq e
    apply h Q hq
    intro i j ne
    simpa only [count_product hp size,count_product hq size] using e i j ne

/-- For an admissible family `P` of 240 vectors, the bits `probe(1,1,1) % 5 = 2` on all distinct pairs
determine its labelled Gram matrix among admissible families on the same indices. The residues of
`formula 1 1 1 c` at the counts `c = 1` and `c = 27` are 2 and 3 modulo 5. The call to `decide
+kernel` proves that the two tests for residue 2 give different Boolean values, as `processed`
requires. -/
theorem bit :
    ∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) →
        Carrier.gram P = Carrier.gram Q := by
  intro Q hq same
  -- apply `processed` with the bit `y % 5 = 2`; kernel reduction proves that this bit differs at the
  -- counts 1 and 27
  apply (processed hp size 1 1 1 (fun y => decide (y % 5 = 2))).mpr (by decide +kernel) Q hq
  exact fun i j ne => decide_eq_decide.mpr (same i j ne)

omit hp size [Fintype I] [DecidableEq I] in
/-- For `0 < m < 5` and any `w, a, b`, `formula w a b 1` and `formula w a b 27` agree modulo `m`. If `m`
divides 56 (`m = 1, 2, 4`), both are divisible by `m` because the factor `56w` occurs to a positive
power. Otherwise `m = 3`, and `n^27 = n` modulo 3 for every `n` (checked on the residues 0, 1, 2);
multiplying by `n^r` gives `n^(r+27) = n^(r+1)` modulo 3. The exponents of corresponding factors at
`c = 1` and `c = 27` differ by 26, and the last factor is `n^1` against `n^27`. -/
private theorem collapse (w a b m : ℕ) (pos : 0 < m) (lt : m < 5) :
    formula w a b 1 ≡ formula w a b 27 [MOD m] := by
  by_cases div : m ∣ 56
  · have zero (c : ℕ) : m ∣ formula w a b c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow (dvd_mul_of_dvd_left div w) (by omega : 128+c ≠ 0)) _) _) _
    exact (Nat.modEq_zero_iff_dvd.mpr (zero 1)).trans (Nat.modEq_zero_iff_dvd.mpr (zero 27)).symm
  -- if `m` does not divide 56, of 1, 2, 3, 4 only `m = 3` remains
  have eq : m = 3 := by interval_cases m <;> first | rfl | exact (div (by decide)).elim
  subst m
  -- `n^27 = n` modulo 3: reduce `n` modulo 3 and check the three residues
  have step (n : ℕ) : n ^ 27 ≡ n [MOD 3] := by
    have u := Nat.mod_modEq n 3
    refine ((u.pow 27).symm.trans ?_).trans u
    have small := Nat.mod_lt n (by decide : 0 < 3)
    generalize n % 3 = r at *
    interval_cases r <;> decide
  -- multiply by `n^r`: `n^(r+27) = n^(r+1)` modulo 3
  have shift (n r : ℕ) : n^(r+27) ≡ n^(r+1) [MOD 3] := by
    rw [pow_add,pow_succ]
    exact (Nat.ModEq.refl _).mul (step n)
  -- use `shift` with offset 128 for the exponents 129 and 155, and with offset 28 for the exponents 55
  -- and 29 of each single-boost factor; use `step` for the exponents 1 and 27; multiply the
  -- congruences
  exact ((((shift (56*w) 128).symm.mul (shift (56*w+a) 28)).mul
    (shift (56*w+b) 28)).mul (by simpa only [pow_one] using (step (56*w+a+b)).symm :
      (56*w+a+b)^1 ≡ (56*w+a+b)^27 [MOD 3]))

/-- No modulus `m` with `0 < m < 5` works, for any `w, a, b`: by `collapse` the recoded values
at counts 1 and 27 agree, so by `processed` the recoded probes cannot determine the Gram
matrix. So modulus 5 in `bit` is the smallest possible. -/
theorem no_smaller (w a b m : ℕ) (pos : 0 < m) (lt : m < 5) :
    ¬ (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → probe P w a b i j % m = probe Q w a b i j % m) →
        Carrier.gram P = Carrier.gram Q) :=
  fun h => (processed hp size w a b (fun y => y % m)).mp h (collapse w a b m pos lt)


/-- For distinct `i, j`, the probe at `w = a = b = 1` is 2 modulo 5 iff `P i . P j = -1/2`. By
`count_product` the probe is `formula 1 1 1 c`; its residues for the four rows of `table` (`c = 0,
1, 12, 27`) are 1, 2, 1, 3, so 2 occurs only at `c = 1`, i.e. inner product -1/2. -/
theorem residue (i j : I) (ne : i ≠ j) :
    probe P 1 1 1 i j % 5 = 2 ↔ P i ⬝ᵥ P j = -1/2 := by
  rw [count_product hp size]
  -- the four rows of `table`: (inner product, count)
  rcases table P hp.1 hp.2 size i j ne with h|h|h|h <;>
    -- for each common-contact count, `decide +kernel` settles whether the residue is 2; only count 1
    -- passes, and `table` pairs it with inner product -1/2
    rw [h.1,h.2] <;> first | exact iff_of_true (by decide +kernel) rfl |
      exact iff_of_false (by decide +kernel) (by norm_num)

/-- For admissible `P` and `Q` on the same 240 indices, at `w = a = b = 1`, the residue-2 bits agree on
all distinct pairs exactly when the labelled Gram matrices agree. The forward direction is `bit`;
the converse holds because the bit is the predicate `inner product = -1/2` (`residue`). -/
theorem bit_iff {Q : Code I} (hq : admissible Q) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) ↔
      Carrier.gram P = Carrier.gram Q := by
  -- forward is `bit`; for the converse rewrite both bits by `residue` and use equal Gram entries
  refine ⟨bit hp size Q hq,fun h i j ne => ?_⟩
  rw [residue hp size i j ne,residue hq size i j ne]
  exact iff_of_eq (congrArg (fun v : ℝ => v = -1/2) (congrFun (congrFun h i) j))

/-- The bits agree on all distinct pairs exactly when the entropy profiles of the two contact families
agree. A pair `(c, e)` belongs to the profile (`Equivalence.profile`) if there is a nonnegative
weight table with each contact row summing to 1, column totals `c` taken over contact entries, and
total entropy at least `e`. The entropy is the sum of `-u * log u` over the contact entries of
weight `u`, with a zero term at `u = 0`. `Bridge.Equivalence.profile_iff_gram` equates profile
equality with Gram equality for these families, and `bit_iff` equates Gram equality with agreement
of the bits. -/
theorem bit_iff_entropy {Q : Code I} (hq : admissible Q) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe Q 1 1 1 i j % 5 = 2)) ↔
      Equivalence.profile (neighbors P) = Equivalence.profile (neighbors Q) := by
  rw [bit_iff hp size hq,Equivalence.profile_iff_gram P Q hp.1 hq.1 hp.2 hq.2 size]
  exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => funext fun i => funext (h i)⟩

/-- For an admissible family of 240 vectors at `w = a = b = 1`, a permutation `sigma` of the indices
preserves the off-diagonal residue-2 bits (at `(i, j)` iff at `(sigma i, sigma j)`) exactly when it
preserves every inner product. Relabelling `P` by `sigma` gives another admissible family `P .
sigma`; its bits at `(i, j)` are the bits of `P` at `(sigma i, sigma j)` (`residue`), and `bit_iff`
compares the two Gram matrices. -/
theorem symmetry (σ : Equiv.Perm I) :
    (∀ i j, i ≠ j → (probe P 1 1 1 i j % 5 = 2 ↔ probe P 1 1 1 (σ i) (σ j) % 5 = 2)) ↔
      (∀ i j, P (σ i) ⬝ᵥ P (σ j) = P i ⬝ᵥ P j) := by
  -- the relabelled family `P . sigma` is admissible, since `sigma` is a bijection
  have hq : admissible (P ∘ σ) :=
    ⟨fun x => hp.1 (σ x),fun x y xy => hp.2 _ _ (σ.injective.ne xy)⟩
  -- the bit of `P` at `(sigma i, sigma j)` is the bit of `P . sigma` at `(i, j)`, both being `inner
  -- product = -1/2` (`residue`)
  have e (i j : I) (ne : i ≠ j) :
      probe P 1 1 1 (σ i) (σ j) % 5 = 2 ↔ probe (P ∘ σ) 1 1 1 i j % 5 = 2 := by
    rw [residue hp size _ _ (σ.injective.ne ne),residue hq size _ _ ne]
    rfl
  -- forward: equal bits give equal Gram matrices for `P` and `P . sigma` by `bit_iff`
  constructor
  · intro h i j
    have g := (bit_iff hp size hq).mp (fun a b ne => (h a b ne).trans (e a b ne))
    exact (congrFun (congrFun g i) j).symm
  -- backward: equal Gram matrices give equal bits by `bit_iff`
  · intro h i j ne
    rw [e i j ne]
    exact (bit_iff hp size hq).mpr (funext fun a => funext fun b => (h a b).symm) i j ne

end Bridge.Tiny
