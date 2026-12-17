import Recon.Roots
/-!
What this file proves, in plain words. The type A example of the abstract classification in
`Recon.Counts`. An element of `Root X` is an ordered pair `(a, b)` of distinct elements of a
finite set `X` with `n` elements, standing for the vector `e_a - e_b`; `gram` is the inner
product, with values 2 (same root), 1, 0, -1 and -2 (opposite root). For every pair of
distinct roots the common-contact counts follow the table `n-3, 2, 1, 0` at the inner
products `1, 0, -1, -2` (`catalog`). For `n >= 4`, `gram` is signed with diagonal 2
(`signed`): reversing a root gives its opposite, the counts `n-3`, 2 and 1 are positive at
the three non-opposite off-diagonal levels, and the roots `(a,b)` and `(a,c)` give a level-1
pair when `a`, `b` and `c` are distinct. For `n >= 4`, compare signed matrices on the same
roots with diagonal 2, count table `table n`, and contact row size `2*(n-2)`. A recoding `f`
identifies the type A Gram matrix in this class iff `f (n-3) != f 1` (`criterion`). At `n =
4` the two counts coincide, so every recoding fails (`obstruction_four`). In this range the
count-1 bit works iff `n >= 5` (`bit`), and the remainder after division by `m` works iff
`m` does not divide `n-4` (`arithmetic`). For comparison, the 240 roots of E8 have the
counts 1 and 27 at the two signed levels, which differ by 26.

Idea of the argument. For distinct roots `(a,b)` and `(a,c)` sharing the first entry, the
inner product is 1 and the common contacts are exactly the roots `(a,x)` with `x` outside
`{a,b,c}`, giving `n-3` contacts (`same_first`). For a shared second entry, reverse both
roots and each candidate common neighbour; since `(-u) . (-v) = u . v`, reversal gives a
bijection between the two sets of common neighbours, and the case becomes a shared first
entry (`reverse_count`). When the first entries differ and the second entries differ, the
candidate common contacts are `(i.a, j.b)` and `(j.a, i.b)`, and each contributes one unless
its own endpoints coincide: the count is 2, 1 or 0 according as neither, one or both of `i.a
= j.b`, `j.a = i.b` hold (`cross`). Then `Recon.recoding` applies, using `catalog` for the
count table and `degree` for the row size.

Route compared with the literature. `Recon.Roots` lists Humphreys as background on finite
reflection groups from a catalogue entry, and records Browne and O Cathain, Proposition 3.8,
for the degree formula `2*(n-2)` in type A. The pair counts in this file follow from
`same_first`, `reverse_count` and `cross`. We did not find a published statement of this
reconstruction criterion in the sources consulted, and we read no published proof to compare
with; no outside source is cited for this file.
-/
noncomputable section
namespace Recon.A
open Finset
variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The common-contact count of two distinct roots as a function of their inner product `x`:
`n-3` for `x = 1`, `1` for `x = -1`, `2` for `x = 0`, and `0` otherwise (`x = -2`). -/
def table (n : ℕ) (x : ℝ) : ℕ :=
  if x = 1 then n-3 else if x = -1 then 1 else if x = 0 then 2 else 0

/-- For distinct roots `i, j`, the inner product is one of `-2, -1, 0, 1`, and the number of common
contacts follows `table`. By cases: a shared first entry gives inner product 1 and `n-3` contacts
(`same_first`); a shared second entry reduces to that case by reversing both roots and the
candidates (`reverse_count`); otherwise the first entries differ and the second entries differ, and
`cross` counts the contacts from the two coincidences `i.a = j.b` and `j.a = i.b`: each coincidence
subtracts one from the inner product and removes one of the two candidate contacts, so zero, one or
two coincidences give inner products 0, -1, -2 and counts 2, 1, 0. -/
theorem catalog (i j : Root X) (ne : i ≠ j) :
    (gram i j = -2 ∨ gram i j = -1 ∨ gram i j = 0 ∨ gram i j = 1) ∧
    count gram i j = table (Fintype.card X) (gram i j) := by
  by_cases a : i.a = j.a
  · have b : i.b ≠ j.b := fun h => ne (Root.ext a h)
    rw [(pos i j).mpr (.inl ⟨a,b⟩),same_first i j a b]
    norm_num [table]
  -- case 2: the second entries agree (reverse both roots to reduce to case 1)
  by_cases b : i.b = j.b
  · rw [(pos i j).mpr (.inr ⟨b,a⟩),← reverse_count i j,same_first (rev i) (rev j) b a]
    norm_num [table]
  -- case 3: the first entries differ and the second entries differ; `cross` gives the count from the
  -- two coincidences `i.a = j.b`, `j.a = i.b`
  rw [cross i j a b]
  simp only [gram,if_neg a,if_neg b,eq_comm (a := i.b) (b := j.a)]
  -- check the four combinations of the coincidences against the inner product and `table`
  split_ifs <;> norm_num [table]

/-- For `n >= 4`, `gram` is a signed configuration (`Recon.Signed`) with `d = 2`: the diagonal is 2, the
matrix is symmetric, off-diagonal entries are `-2, -1, 0, 1` (`catalog`), each root has an opposite
(`rev`, `flip`), two distinct non-opposite roots have a common contact (their counts are `n-3`, 2 or
1 by `catalog`, all positive for `n >= 4`), and some pair has inner product 1 (take three distinct
elements `a`, `b`, `c` from an embedding of `Fin 4` into `X` and use the roots `(a,b)` and `(a,c)`,
which share their first entry). -/
theorem signed (n : 4 ≤ Fintype.card X) : Signed (gram (X := X)) 2 := by
  refine ⟨by norm_num,diag,sym,fun i j ne => (catalog i j ne).1,
    fun i => ⟨rev i,flip i⟩,?_,?_⟩
  -- meeting: a pair of distinct, non-opposite roots has a positive count, hence a common contact
  · intro i j ne bad
    -- the count is positive in each of the three non-opposite cases, since `n - 3 >= 1`
    have c : 0 < count gram i j := by
      rw [(catalog i j ne).2]
      rcases (catalog i j ne).1 with e|e|e|e
      · exact (bad e).elim
      all_goals norm_num [table,e]; try omega
    -- a positive count gives a witness `k`
    obtain ⟨k,h⟩ := card_pos.mp c
    exact ⟨k,(mem_filter.mp h).2⟩
  -- embed `Fin 4` into `X` (possible since `n >= 4`); the images of positions 0, 1, 2 are distinct, so
  -- the roots from the first image to each of the other two have inner product 1
  · let f := (Fin.castLEEmb n).trans (Fintype.equivFin X).symm.toEmbedding
    let i : Root X := ⟨f 0,f 1,f.injective.ne (by decide)⟩
    let j : Root X := ⟨f 0,f 2,f.injective.ne (by decide)⟩
    exact ⟨i,j,(pos i j).mpr (.inl ⟨rfl,f.injective.ne (by decide : (1 : Fin 4) ≠ 2)⟩)⟩

/-- `works X f` means that the off-diagonal counts recoded by `f` identify the type A Gram matrix among
signed matrices on `Root X` with diagonal 2, count table `table n` and row size `2 * (n-2)`, where
`n` is the size of `X`. -/
def works (X : Type*) [DecidableEq X] [Fintype X] {T : Type*} (f : ℕ → T) :=
  complete (gram (X := X)) 2 (table (Fintype.card X)) (2*(Fintype.card X-2))
    (fun G i j => f (count G i j))

/-- For `n >= 4`, `works X f` iff `f (n-3) != f 1`: the recoding must separate the counts at the
two signed levels. This is `Recon.recoding` for `gram`, where `degree` gives the row size
`2 (n-2)` and the table values are `n-3` at level 1 and `1` at level -1. -/
theorem criterion (n : 4 ≤ Fintype.card X) {T : Type*} (f : ℕ → T) :
    works X f ↔ f (Fintype.card X - 3) ≠ f 1 := by
  unfold works
  rw [recoding (signed n) (fun i j ne => (catalog i j ne).2) degree f]
  norm_num [table]

/-- For `n = 4`, no recoding works: the two signed levels both have count 1 (`n-3 = 1`), so
every recoding merges them. -/
theorem obstruction_four (n : Fintype.card X = 4) {T : Type*} (f : ℕ → T) :
    ¬ works X f := by
  rw [criterion (show 4 ≤ Fintype.card X by omega) f,n]
  simp

/-- The bit "the count is 1" works iff `n >= 5`: by `criterion` it works iff `n-3 != 1`, that is
`n != 4`, and `n >= 4` is assumed. -/
theorem bit (n : 4 ≤ Fintype.card X) :
    works X (fun c => decide (c = 1)) ↔ 5 ≤ Fintype.card X := by
  rw [criterion n]
  simp
  <;> omega

/-- For `n >= 4`, the residue modulo `m` identifies the matrix in the comparison class of `works`
exactly when `m` does not divide `n-4`. By `criterion` the counts `n-3` and `1` must differ modulo
`m`; they differ by `n-4`, and congruence is divisibility of the difference (`Nat.modEq_iff_dvd'`).
The theorem also allows `m = 0`. In Lean, `k % 0 = k`, so in that case the readout keeps the full
count. -/
theorem arithmetic (n : 4 ≤ Fintype.card X) (m : ℕ) :
    works X (fun c => c % m) ↔ ¬ m ∣ Fintype.card X - 4 := by
  rw [criterion n,ne_comm]
  have e : Fintype.card X - 4 = Fintype.card X - 3 - 1 := by omega
  rw [e]
  exact not_congr (Nat.modEq_iff_dvd' (by omega))

end Recon.A
