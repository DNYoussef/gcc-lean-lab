import Recon.Signed
import Bridge.Equivalence
import Bridge.Arithmetic
/-!
What this file proves, in plain words. This is the abstract version of `Bridge.Coarse`, for
any "signed" configuration (`Recon.Signed`): a symmetric matrix `G` with diagonal `d > 1`
and off-diagonal entries `-d`, `-1`, 0 or 1, in which every index has an opposite (an index
whose row is the negative of its own), any two distinct non-opposite indices have a common
index at level 1, and some pair is at level 1. Write `rows G i` for the indices `j` with `G
i j = 1` and `count G i j` for the number of indices at level 1 from both `i` and `j`. Fix a
count table `v` (`count = v (G i j)` off the diagonal) and a row size `r` (every index has
`r` level-1 contacts). Among signed matrices with these same parameters, a readout whose
value at level `x` is `L x` throughout the comparison class identifies `G` exactly when `L 1
!= L (-1)` (`sensor`). For a recoding `f` of the count, `L x = f (v x)` (`recoding`). The
same condition applies to a recoding of the calibrated measurement, because `measurement`
makes that measurement equal to the count (`measured`). If `v (-1) <= v 1`, reduction modulo
`m` works exactly when `m` does not divide `v 1 - v (-1)` (`modulus`). For `r > 0` and `q >
1`, the programmed interaction divided by `log q` is the count (`measurement`).

Idea of the argument. If `f` merges the two signed levels, swap an index with its opposite:
the permuted matrix is again signed (`relabel`), has the same count table and row sizes
(`perm_count`, `perm_regular`) and produces the same readout, but differs from `G`
(`obstruction`). If `f` separates them, `restore` of `Recon.Signed` recovers `G`. Choose a
level `t` from `1` and `-1` whose label differs from the label of level 0. Its label reveals
the edges at level `t` (together with the opposite pairs, if they share the label). Two
distinct non-opposite indices have a common neighbour at level 1, and reversing that
neighbour gives one at level -1; for an opposite pair, the two entries at any candidate
neighbour are negatives of each other, and no number lies in `{t, -d}` together with its
negative (`t` is 1 or -1 and `d > 1`), so an opposite pair has no common edge neighbour. The
edge relation therefore identifies the opposite pairs. Once those are known, reversing one
endpoint reveals the other signed level. The probe part uses `programmed` of `Bridge.Probes`
with row size `r`.

Route compared with the literature. Swapping an opposite pair negates the matrix entries
between that pair and its complement. `Recon.Signed` cites Nozaki for the corresponding
antipodal sign change in the geometric description of Seidel switching. No published proof
of this readout criterion was read, and we did not find the classification stated in the
sources consulted.
-/
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I T : Type*} [Fintype I]
/-- The row of `i`: the indices `j` with `G i j = 1` (the contacts of `i`). -/
def rows (G : Gram I) (i : I) := univ.filter fun j => G i j = 1
/-- The number of indices `k` with `G i k = 1` and `G j k = 1`: the common contacts of `i` and
`j`. -/
def count (G : Gram I) (i j : I) := (univ.filter fun k => G i k = 1 ∧ G j k = 1).card
/-- The common-contact count follows the table `v` off the diagonal: `count G i j = v (G i j)`
for `i != j`. -/
def hasTable (G : Gram I) (v : ℝ → ℕ) :=
  ∀ i j, i ≠ j → count G i j = v (G i j)
/-- Every index has exactly `r` level-1 contacts: `(rows G i).card = r` for all `i`. -/
def regular (G : Gram I) (r : ℕ) := ∀ i, (rows G i).card = r
/-- The readout identifies `G`: every signed `H` (same `d`) with the same count table `v`, the
same row size `r` and the same readout off the diagonal is equal to `G`. -/
def complete (G : Gram I) (d : ℝ) (v : ℝ → ℕ) (r : ℕ)
    (readout : Gram I → I → I → T) :=
  ∀ H, Signed H d → hasTable H v → regular H r →
    (∀ i j, i ≠ j → readout G i j = readout H i j) → G = H
variable {G H : Gram I} {d : ℝ} {v : ℝ → ℕ} {r : ℕ}

/-- Relabelling the indices by a permutation `sigma` relabels the counts:
`count (permute G sigma) i j = count G (sigma i) (sigma j)`. The map `k -> sigma k` is a
bijection between the two sets being counted. -/
theorem perm_count (G : Gram I) (σ : Equiv.Perm I) (i j : I) :
    count (permute G σ) i j = count G (σ i) (σ j) := by
  apply card_bij (fun k _ => σ k)
  · intro k hk; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ e => σ.injective e
  · intro k hk; exact ⟨σ.symm k,by simpa [permute] using hk,σ.apply_symm_apply _⟩

/-- Relabelling preserves the row size: the row of `i` in `permute G sigma` corresponds under
`sigma` to the row of `sigma i` in `G`. -/
theorem perm_regular (reg : regular G r) (σ : Equiv.Perm I) : regular (permute G σ) r := by
  intro i
  -- compare with the row of `sigma i` in `G`, which has `r` elements
  rw [← reg (σ i)]
  unfold rows
  apply card_bij (fun k _ => σ k)
  · intro k hk; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ e => σ.injective e
  · intro k hk; exact ⟨σ.symm k,by simpa [permute] using hk,σ.apply_symm_apply _⟩

/-- Fix a signed `G` with diagonal `d`, count table `v` and row size `r`. Suppose that for every signed
`H` with the same parameters and every `i != j`, the readout is `R H i j = f (H i j)` (hypothesis
`factor`). Then the off-diagonal readings identify `G` iff `f 1 != f (-1)`. If `f 1 = f (-1)`,
swapping an index with its opposite (`obstruction`) gives a different signed matrix with the same
table, row size and, by `factor`, the same off-diagonal readings. If `f 1 != f (-1)`, `restore`
recovers `G`. -/
theorem sensor (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (R : Gram I → I → I → T) (f : ℝ → T)
    (factor : ∀ H, Signed H d → hasTable H v → regular H r →
      ∀ i j, i ≠ j → R H i j = f (H i j)) :
    complete G d v r R ↔ f 1 ≠ f (-1) := by
  constructor
  -- forward: assume the readout identifies `G` but `f` merges the two signed levels
  · intro ok loss
    -- swap an index with its opposite (`obstruction`): a permutation with the same recoded levels
    -- but a different matrix
    obtain ⟨σ,s,bad⟩ := obstruction g f loss
    -- the permuted matrix has the same count table
    have pt : hasTable (permute G σ) v := fun i j ne =>
      (perm_count G σ i j).trans (tab _ _ (σ.injective.ne ne))
    -- `bad` says `G` differs from the permuted matrix; contradict it with the identification
    apply bad
    -- the permuted matrix is signed (`relabel`), has the table and row size, so `ok` applies;
    -- it remains to show the readouts agree
    apply ok _ (relabel g σ) pt (perm_regular reg σ)
    intro i j ne
    -- use `factor` to write both readouts as `f` of their levels, then `s` to equate the recoded levels
    rw [factor G g tab reg i j ne,factor _ (relabel g σ) pt (perm_regular reg σ) i j ne,s i j ne]
  intro sep H h u b same
  -- `restore` needs the levels to agree after applying `f`
  apply restore g h f sep
  intro i j ne
  -- `f` of the level is the readout (`factor`), and the readouts agree by hypothesis
  rw [← factor G g tab reg i j ne,← factor H h u b i j ne,same i j ne]

/-- For readouts `f (count A i j)`, the readout identifies `G` iff `f (v 1) != f (v (-1))`: the
recoding must separate the counts of the two signed levels. This is `sensor` with the
level-function `x -> f (v x)`, since the count is `v` of the level. -/
theorem recoding (g : Signed G d) (tab : hasTable G v) (reg : regular G r) (f : ℕ → T) :
    complete G d v r (fun A i j => f (count A i j)) ↔ f (v 1) ≠ f (v (-1)) :=
  sensor g tab reg _ (fun x => f (v x)) (fun _ _ t _ i j ne => congrArg f (t i j ne))

/-- For the readout `count mod m` (and `v (-1) <= v 1`): it identifies `G` iff `m` does not divide
`v 1 - v (-1)`. Two numbers are congruent modulo `m` iff `m` divides their difference
(`Nat.modEq_iff_dvd'`), so `f (v 1) != f (v (-1))` means `m` does not divide it.
The theorem also allows `m = 0`.
In Lean, `k % 0 = k`, so in that case the readout keeps the full count. -/
theorem modulus (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (le : v (-1) ≤ v 1) (m : ℕ) :
    complete G d v r (fun A i j => count A i j % m) ↔ ¬ m ∣ v 1 - v (-1) := by
  -- apply `recoding` with `f n = n % m`; `!=` is `not` of congruence
  rw [recoding g tab reg (fun n => n % m),ne_comm]
  -- congruence modulo `m` of the two counts is divisibility of their difference
  exact not_congr (Nat.modEq_iff_dvd' le)

variable [DecidableEq I]
/-- The number of rows of `rows G` containing both `i` and `j` is `count G i j`: `k` is a
common contact of `i` and `j` iff `i` and `j` are both in the row of `k` (using symmetry of
`G`). -/
theorem shared_count (g : Signed G d) (i j : I) :
    shared (rows G) i j = count G i j := by
  -- unfold both counts as sizes of filtered sets and compare the sets
  unfold shared count
  congr 1
  ext k
  -- `j` is in the row of `k` iff `G k j = 1`, which by symmetry is `G j k = 1`
  simp [rows,g.sym k i,g.sym k j]

/-- The measured value of the pair `(i, j)` at level `q`: the probe interaction on the rows of
`G`, with strengths `r*q` and `r*(q^2-1)`, divided by `log q`. -/
def experiment (G : Gram I) (r : ℕ) (q : ℝ) (i j : I) :=
  interaction (rows G) i j (r*q) (r*(q^2-1)) / Real.log q

/-- For a signed matrix `G` whose contact rows all have size `r > 0`, and for `q > 1`, `experiment G r q
i j = count G i j`. By symmetry a row contains both indices exactly when its index is a common
contact (`shared_count`). The programmed probe (`programmed`) multiplies this count by `log q`, and
the division by `log q > 0` removes that factor. -/
theorem measurement (g : Signed G d) (reg : regular G r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) : experiment G r q i j = count G i j := by
  -- apply the programmed probe, replace the shared-row count by `count`, and cancel `log q`
  -- (nonzero since `q > 1`)
  rw [experiment,programmed _ hr reg i j hq,shared_count g,mul_div_cancel_right₀ _
    (Real.log_pos hq).ne']

/-- For the readout `f (experiment A r q i j)` with `r > 0` and `q > 1`, the readout identifies
`G` iff `f (v 1) != f (v (-1))`. On signed matrices with table `v` and row size `r` the
measured value is the count (`measurement`), which is `v` of the level, so `sensor` applies. -/
theorem measured (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (hr : 0 < r) {q : ℝ} (hq : 1 < q) (f : ℝ → T) :
    complete G d v r (fun A i j => f (experiment A r q i j)) ↔
      f (v 1) ≠ f (v (-1)) :=
  sensor g tab reg _ (fun x => f (v x)) (fun H h t b i j ne => by
    rw [measurement h b hr hq,t i j ne])

end Recon
