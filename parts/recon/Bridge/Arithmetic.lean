import Bridge.Equivalence
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib

/-! A simultaneous arithmetic probe. Select one odd prime greater than the
row size per requested pair. One vector of strictly positive integer inputs
works for every row family, without knowing the incidence relation.

What this file proves, in plain words. A "row family" is a list of subsets
`S j` of an index set `I`, all of the same size `d`. Feed one list of positive
integers `z` to it: add up `z` over each subset, then multiply the row sums
together. This single whole number is `output S z`. The file shows that `z`
can be chosen BEFORE the row family is known, so that for each requested pair
`(a t, b t)` of positions the exponent of a chosen prime `P t` in `output S z`
is exactly the number of rows of `S` that contain both `a t` and `b t`
(`pack`). So one integer carries every pair count at once.

Idea of the argument. Work modulo `p^2` for a prime `p` with `d < p` and `p`
odd, and `d > 0`. Choose each input to be `2` plus a bump: `d*(p-1)` is added
once for each of `a` and `b` that the position equals (twice at a position
where `a = b`), and `0` elsewhere. A row sum of `d` inputs is then
congruent modulo `p^2` to `2d` if the row contains neither position, to
`d*(p+1)` if it contains exactly one, and to `2*d*p` if it contains both. Since `p` divides none of
`2`, `d`, `p+1`, only the last case is divisible by `p`, and it is divisible
exactly once, so the row contributes `1` to the exponent of `p` and the other
rows contribute `0`. The exponent of a prime in a product is the sum of the
exponents of the factors. The Chinese remainder theorem (residues modulo
pairwise coprime moduli can be prescribed independently) lets one `z` do this
for every pair's prime simultaneously (the primes must be distinct). The theorem `real_reading`
links the integer to the real-valued soft-maximum reading `field` of
`Bridge.Equivalence`: the logarithm of `output S z` equals that reading at
the inputs `log (z i)`.

Route compared with the literature. The ingredients (Chinese remainder
theorem, p-adic valuation of a product) are undergraduate facts and we cite
no source for them. We did not find the combined construction, an integer
whose prime exponents read out incidence counts of an unknown row family,
stated in the sources consulted. The soft maximum itself is the
`h = 1` case of the Maslov operation `u +_h v = h log (exp (u/h) + exp (v/h))`
of [Litvinov2005] (section 2, full text read) for two inputs; iterating that operation
gives the formula for any nonempty finite row.

References.
[Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and
Tropical Mathematics: a Very Brief Introduction", arXiv:math/0501038, 2005.
-/
noncomputable section
namespace Bridge.Arithmetic
open Finset Real Bridge.Probes
variable {I J T : Type*} [DecidableEq I] [Fintype J] [Fintype T]

/-- The aggregate integer: the product over rows `j` of the sum of the inputs `z`
over the row's subset `S j`. -/
def output (S : J → Finset I) (z : I → ℕ) := ∏ j, ∑ k ∈ S j, z k

omit [DecidableEq I] in
/-- For nonempty rows and positive inputs, the logarithm of the integer `output S z`
is the soft-maximum reading `field S` taken at the inputs `log (z i)`. This holds because
`log (sum of exp (log z))` is `log (sum of z)` and the logarithm of a product of
positive numbers is the sum of the logarithms. -/
theorem real_reading [Fintype I] (S : J → Finset I) (ne : ∀ j, (S j).Nonempty)
    (z : I → ℕ) (pos : ∀ i, 0 < z i) :
    log (output S z) = Equivalence.field S (fun i => log (z i)) := by
  -- every row sum is positive: a nonempty sum of positive numbers
  have row (j : J) : 0 < ∑ k ∈ S j, (z k : ℝ) :=
    sum_pos (fun i _ => Nat.cast_pos.mpr (pos i)) (ne j)
  -- unfold both sides: exp (log z) = z for z > 0, so the soft maximum of the
  -- logs is the log of the plain row sum
  simp only [output,Nat.cast_prod,Nat.cast_sum,Equivalence.field,GK.Maslov.smoothMax,
    div_one,one_mul,exp_log (Nat.cast_pos.mpr (pos _))]
  exact log_prod (fun j _ => (row j).ne')

/-- Congruent inputs have congruent sums: if `f i` and `g i` agree modulo `m` for each
`i`, so do their sums over any finite set (congruences can be added). -/
theorem sum_congruent {f g : I → ℕ} {m : ℕ} (h : ∀ i, f i ≡ g i [MOD m]) (s : Finset I) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  -- induction on the finite set, adding one element at a time
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Nat.ModEq.refl 0
  | @insert i s n ih => rw [sum_insert n,sum_insert n]; exact (h i).add ih

omit [Fintype J] in
/-- The p-adic valuation (exponent of the prime `p`) of a product of positive naturals is
the sum of the valuations of the factors. -/
theorem valuation_product {p : ℕ} [Fact p.Prime] (f : J → ℕ) (h : ∀ i, 0 < f i)
    (s : Finset J) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  -- induction on the finite set; one new factor uses `padicValNat.mul`, which needs
  -- both factors nonzero
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    rw [prod_insert n,sum_insert n,padicValNat.mul (h i).ne'
      (prod_pos (fun j _ => h j)).ne',ih]

/-- If `z > 0` is congruent to `p*d` modulo `p^2` and `p` does not divide `d`, then `p`
divides `z` exactly once. -/
theorem valuation_one {p z d : ℕ} (hp : p.Prime) (hz : 0 < z) (hd : ¬p ∣ d)
    (h : z ≡ p*d [MOD p^2]) : padicValNat p z = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  -- p divides z: z and p*d agree modulo p^2, hence modulo p, and p divides p*d
  have t : p ∣ z := (h.dvd_iff (by simp [pow_two])).mpr (dvd_mul_right _ _)
  -- p^2 does not divide z: otherwise p^2 divides p*d, so p divides d, contradiction
  have u : ¬ p^2 ∣ z := by
    intro e
    have f := (h.dvd_iff dvd_rfl).mp e
    rw [pow_two,Nat.mul_dvd_mul_iff_left hp.pos] at f
    exact hd f
  -- "p^1 divides z" gives valuation at least 1, "p^2 does not divide z" gives
  -- valuation below 2
  have a := (padicValNat_dvd_iff_le (p := p) (n := 1) hz.ne').mp (by simpa using t)
  rw [padicValNat_dvd_iff_le hz.ne'] at u
  omega

/-- The bump added to input `k`: `d*(p-1)` for each of the two chosen positions `a`, `b`
that `k` equals, and `0` otherwise. -/
def bump (d p : ℕ) (a b k : I) : ℕ :=
  (if k = a then d*(p-1) else 0) + (if k = b then d*(p-1) else 0)

/-- Row test for one prime. Let `d > 0` and `p` be an odd prime with `d < p`, and let every
input be congruent to `2 + bump` modulo `p^2`. A row `s` of exactly `d` positions has
`p`-adic valuation `1` if it contains both `a` and `b`, and `0` otherwise. The row sum is
`2d`, `d*(p+1)` or `2*d*p` modulo `p^2` according as it contains neither, one or both
positions, and only the last is divisible by `p`. -/
theorem row_count {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (odd : 2 < p) (large : d < p)
    (a b : I) (z : I → ℕ) (pos : ∀ i, 0 < z i)
    (enc : ∀ i, z i ≡ 2 + bump d p a b i [MOD p^2]) (s : Finset I) (sz : s.card = d) :
    padicValNat p (∑ i ∈ s, z i) = if a ∈ s ∧ b ∈ s then 1 else 0 := by
  -- add the congruences over the row: the row sum is congruent to the sum of
  -- `2 + bump`, which is `2d` plus `d*(p-1)` for each of `a`, `b` in the row
  have c := sum_congruent enc s
  simp only [bump,sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul,sz] at c
  -- p divides neither d (since 0 < d < p) nor 2 (since p is odd)
  have u : ¬ p ∣ d := fun y => (not_le.mpr large) (Nat.le_of_dvd hd y)
  have v : ¬ p ∣ 2 := fun y => (not_le.mpr odd) (Nat.le_of_dvd (by decide) y)
  have realpos : 0 < ∑ i ∈ s, z i := sum_pos (fun i _ => pos i) (card_pos.mp (sz.symm ▸ hd))
  -- p does not divide p+1, since it would then divide 1
  have jp : ¬ p ∣ p+1 := by
    intro f
    have e := (Nat.dvd_add_right (dvd_refl p)).mp f
    exact hp.not_dvd_one e
  -- the two arithmetic identities behind the cases "one of a, b" and "both"
  have eq : d*2+d*(p-1)=d*(p+1) := by
    rw [← mul_add]; congr 1; omega
  have eq' : d*2+(d*(p-1)+d*(p-1))=p*(2*d) := by
    have r : p = p-1+1 := by omega
    conv_rhs => lhs; rw [r]
    ring
  -- `p` divides the row sum iff it divides the residue, since `p` divides `p^2`
  have ex := c.dvd_iff (show p ∣ p^2 by simp [pow_two])
  -- four cases: which of a, b lie in the row
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp only [ha,hb,and_self,ite_true,
      and_false,false_and,ite_false,zero_add,add_zero] at c ex ⊢
  -- both in the row: sum is congruent to p*(2d) modulo p^2 and p does not divide 2d
  · rw [eq'] at c
    exact valuation_one hp realpos (by rw [hp.dvd_mul]; tauto) c
  -- exactly one in the row: sum is congruent to d*(p+1) modulo p^2, not divisible by p
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,eq,hp.dvd_mul]; tauto
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,eq,hp.dvd_mul]; tauto
  -- neither in the row: sum is congruent to 2d modulo p^2, not divisible by p
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,hp.dvd_mul]; tauto

/-- Counting for one pair: if the inputs are encoded as in `row_count` for the prime `p`,
and every row has exactly `d` elements, then the exponent of `p` in `output S z` is the
number of rows containing both `a` and `b`. Sum the row exponents (`valuation_product`). -/
theorem one_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (odd : 2 < p) (large : d < p)
    (a b : I) (z : I → ℕ) (pos : ∀ i, 0 < z i)
    (enc : ∀ i, z i ≡ 2 + bump d p a b i [MOD p^2])
    (S : J → Finset I) (reg : ∀ j, (S j).card = d) :
    padicValNat p (output S z) = shared S a b := by
  letI : Fact p.Prime := ⟨hp⟩
  -- each row sum is positive, as needed to split the valuation over the product
  have h (j : J) : 0 < ∑ k ∈ S j, z k :=
    sum_pos (fun k _ => pos k) (card_pos.mp (by rw [reg]; exact hd))
  -- valuation of the product is the sum of the row valuations; each is 1 or 0,
  -- so the total counts the rows containing both positions
  rw [output, valuation_product _ h]
  simp only [row_count hd hp odd large a b z pos enc _ (reg _),sum_boole,shared,Nat.cast_id]

/-- The quantifier order is essential. z is selected before any S is given.

For rows of size `d > 0`, requested pairs `(a t, b t)` and distinct odd primes `P t`
larger than `d`, there is one vector `z` of positive integers (each below
`2 + prod (P t)^2`) such that, for every row family `S` whose rows all have size `d`,
the exponent of `P t` in `output S z` is the number of rows containing both `a t` and
`b t`. The vector `z` comes from the Chinese remainder theorem: the moduli `(P t)^2` are
pairwise coprime, so for each position `k` there is a residue `r k` below their product
that is congruent to the corresponding `bump` modulo every `(P t)^2`; the input is
`2 + r k`. -/
theorem pack {d : ℕ} (hd : 0 < d) (a b : T → I) (P : T → ℕ)
    (prime : ∀ t, (P t).Prime) (odd : ∀ t, 2 < P t) (large : ∀ t, d < P t)
    (inj : Function.Injective P) :
    ∃ z : I → ℕ, (∀ k, 0 < z k ∧ z k < 2 + ∏ t, (P t)^2) ∧
      ∀ (S : J → Finset I), (∀ j, (S j).card = d) →
        ∀ t, padicValNat (P t) (output S z) = shared S (a t) (b t) := by
  let s (t : T) := (P t)^2
  have pos : ∀ t ∈ (univ : Finset T), s t ≠ 0 := fun t _ => pow_ne_zero _ (prime t).ne_zero
  -- squares of distinct primes are coprime
  have cop : Set.Pairwise (↑(univ : Finset T)) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ ne
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (prime i) (prime j)).mpr (inj.ne ne))
  -- Chinese remainder: for each input position k, a residue below the product of the
  -- moduli that equals `bump` modulo every `(P t)^2`
  let z (k : I) := Nat.chineseRemainderOfFinset (fun t => bump d (P t) (a t) (b t) k) s univ pos cop
  refine ⟨fun k => 2 + (z k).val,fun k => ⟨by dsimp; omega,?_⟩,?_⟩
  -- the size bound: the residue is below the product of the moduli
  · exact Nat.add_lt_add_left (Nat.chineseRemainderOfFinset_lt_prod _ s pos cop) 2
  -- for each prime the encoding hypothesis of `one_prime` holds, so its exponent counts
  -- the rows through the pair
  · intro S reg t
    exact one_prime hd (prime t) (odd t) (large t) (a t) (b t) _ (fun k => by dsimp; omega)
      (fun k => (Nat.ModEq.refl 2).add ((z k).property t (mem_univ t))) S reg

end Bridge.Arithmetic
