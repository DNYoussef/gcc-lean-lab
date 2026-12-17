import Recon.Family
/-!
What this file proves, in plain words. A family `S` of finite sets, one set `S i` ("row of `i`") per
index, is "simple" if no index lies in its own row and `i` lies in the row of `j` exactly when `j`
lies in the row of `i`: it is the neighbour sets of a simple graph. The "closed" family `close S`
adds each index to its own row. The central identity is `jump`: for `i != j`, the number of closed
rows containing both `i` and `j` is the number of rows containing both, plus 2 if `j` lies in the
row of `i`, plus 0 otherwise. This is the off-diagonal part of `(A + I)^2 = A^2 + 2 A + I` for the
adjacency matrix `A`, with no regularity or four-level hypothesis. Consequences: the two counts
differ by 2 on edges only, so the bit "the count mod 4 is below 2" changes between the plain and
the closed count exactly on edges (`bit_recovery`, `all_graphs`); for a signed matrix the rows
`rows G` are simple (`simple_rows`); among signed matrices with the same `d`, count table `v` and
row size `r`, a readout `f` of the closed count identifies `G` iff `f (v 1 + 2) != f (v (-1))`
(`closed_rule`), and at least one of the plain and the closed bit identifies `G` (`one_of_two`);
and for type A on `n >= 4` letters the readout "the closed count is 1" identifies the Gram matrix
among the corresponding signed matrices (`all_A`).

Idea of the argument. For distinct `i`, `j`, a closed row `close S k` contains both if the original
row `S k` does, or if `k = i` and `j` is in `S i`, or if `k = j` and `i` is in `S j`. The last two
are new and occur exactly when `i` and `j` are adjacent, which adds the two rows `k = i` and
`k = j`. Adding 2 changes `n mod 4` between the ranges `{0, 1}` and `{2, 3}`, so the bit
`n % 4 < 2` flips: comparing the bit before and after closing reads off adjacency.

Route compared with the literature. A different reconstruction problem is studied in
[BorgwardtEtAl2025] (Theorem 1.2, with an outline of Sections 2 to 4): a labelled graph with no
induced 4-cycle is determined by the set of its distinct closed neighbourhoods, multiplicities
discarded. Its input is that family of sets, not counts of common members, and the outline
describes twin classes, a quotient graph and orbits of a permutation; no count of common members
or matrix identity appears in the part read. So the inputs and the outlined methods differ. We
did not find the identity `jump` used to read adjacency from counts mod 4, or `closed_rule`, in the
sources consulted (searches on closed neighbourhoods and codegrees; the matrix identity itself
is elementary).

References.
[BorgwardtEtAl2025] S. Borgwardt, M. Carr, C. Chen, W. Ge, S. G. Hartke, Y. Huang and A. Moon,
"Reconstruction of C_4-free graphs from the set of closed neighborhoods and digital convexity",
arXiv:2510.21195, 2025.
-/
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I T : Type*} [Fintype I] [DecidableEq I]

/-- The closed family: the row of `i` with `i` itself added. -/
def close (S : I → Finset I) (i : I) := insert i (S i)
/-- `S` is the neighbour family of a simple graph: no index is in its own row, and `i` is in the
row of `j` exactly when `j` is in the row of `i`. -/
def simple (S : I → Finset I) := (∀ i, i ∉ S i) ∧ (∀ i j, i ∈ S j ↔ j ∈ S i)

/-- For a simple family `S` and distinct `i`, `j`, the number of closed rows containing both is the
number of rows containing both, plus 2 if `j` is in the row of `i`. No regularity or four-level
hypothesis is needed. This is the off-diagonal part of `(A + I)^2 = A^2 + 2 A + I`. -/
theorem jump {S : I → Finset I} (s : simple S) (i j : I) (ne : i ≠ j) :
    shared (close S) i j = shared S i j + if j ∈ S i then 2 else 0 := by
  -- `C` is the set of indices whose row contains both `i` and `j`
  let C := univ.filter fun k => i ∈ S k ∧ j ∈ S k
  -- adjacent case: the closed rows containing both are those of `C` together with the rows of `i`
  -- and of `j` themselves (the row of `i` gains `i`, and still holds `j`). `grind` checks this
  -- equality of sets from `simple`
  by_cases e : j ∈ S i
  · have h := (s.2 i j).mpr e
    have eq : (univ.filter fun k => i ∈ close S k ∧ j ∈ close S k) = insert i (insert j C) := by
      ext k
      simp only [close,C,mem_filter,mem_insert,mem_univ,true_and]
      grind
    -- `j` is not in `C` (no index is in its own row), and `i` is not in `insert j C`, so the
    -- count is `|C| + 2`
    have a : j ∉ C := by simp [C,s.1 j]
    have b : i ∉ insert j C := by simp [C,s.1 i,ne]
    rw [shared,eq,card_insert_of_notMem b,card_insert_of_notMem a,if_pos e]
    rfl
  -- non-adjacent case: after closing, the row of `i` still lacks `j` and the row of `j` still lacks
  -- `i`, and every other row gains only its own index, so the set of rows containing both is
  -- unchanged; `grind` checks that the two filtered sets are equal
  have h := mt (s.2 i j).mp e
  rw [if_neg e,add_zero]
  unfold shared
  congr 1
  ext k
  simp only [close,mem_filter,mem_insert,mem_univ,true_and]
  grind

/-- The bit `n % 4 < 2`: it changes when 2 is added to `n`. -/
def bit (n : ℕ) := decide (n % 4 < 2)
/-- The pulse of a pair: the bit of the closed count differs from the bit of the plain count. -/
def pulse (S : I → Finset I) (i j : I) :=
  decide (bit (shared (close S) i j) ≠ bit (shared S i j))

/-- In a simple family, for distinct `i`, `j` the pulse is true exactly when `j` is in the row of
`i`: by `jump` the closed count is the plain count plus 2 on edges and equal to it otherwise, and
adding 2 flips `n % 4 < 2` (`omega` checks this for residues mod 4). -/
theorem bit_recovery {S : I → Finset I} (s : simple S) (i j : I) (ne : i ≠ j) :
    pulse S i j = true ↔ j ∈ S i := by
  rw [pulse,jump s i j ne]
  by_cases e : j ∈ S i
  · simp only [e,ite_true,bit,decide_eq_true_eq,iff_true]
    generalize shared S i j = n
    -- both cases of the residue: adding 2 moves it across the boundary between `{0,1}` and `{2,3}`
    by_cases a : n % 4 < 2 <;> simp [a,show (n + 2) % 4 < 2 ↔ ¬ n % 4 < 2 by omega]
  simp [e]

/-- Two simple families with the same pulse on every pair of distinct indices are equal (and
conversely). The pulse reads off adjacency (`bit_recovery`), and the diagonal is empty for both. -/
theorem all_graphs {S U : I → Finset I} (s : simple S) (u : simple U) :
    (∀ i j, i ≠ j → pulse S i j = pulse U i j) ↔ S = U := by
  refine ⟨fun same => ?_,by rintro rfl; simp⟩
  -- compare rows index by index; on the diagonal both rows exclude the index, otherwise use
  -- `bit_recovery`
  funext i
  ext j
  by_cases e : i = j
  · subst j; simp [s.1,u.1]
  rw [← bit_recovery s i j e,← bit_recovery u i j e,same i j e]

variable {G : Gram I} {d : ℝ} {r : ℕ} {v : ℝ → ℕ}
/-- The rows `rows G` of a signed matrix form a simple family: `G i i = d != 1`, and `G` is
symmetric. -/
theorem simple_rows (g : Signed G d) : simple (rows G) := by
  have e : d ≠ 1 := g.big.ne'
  exact ⟨fun i => by simp [rows,g.diag,e],fun i j => by simp [rows,g.sym i j]⟩

/-- Among signed matrices with the same `d`, table `v` and row size `r`, reading the closed count
through `f` identifies `G` exactly when `f (v 1 + 2) != f (v (-1))`: the closed count at level 1
is `v 1 + 2` by `jump`, and at level -1 it is `v (-1)`. This is `sensor` with the off-diagonal level
function sending `x` to `f (v x + 2)` if `x = 1` and to `f (v x)` otherwise. -/
theorem closed_rule (g : Signed G d) (tab : hasTable G v) (reg : regular G r) (f : ℕ → T) :
    complete G d v r (fun H i j => f (shared (close (rows H)) i j)) ↔
      f (v 1 + 2) ≠ f (v (-1)) := by
  -- apply `sensor` to the closed count; for distinct `i`, `j` and a signed `H` with the same table and
  -- row size, `shared_count` and the table give the plain count `v (H i j)`, and `jump` adds 2 at
  -- level 1 and 0 at the other levels
  have z := sensor g tab reg (fun H i j => f (shared (close (rows H)) i j))
    (fun x => f (v x + if x = 1 then 2 else 0)) (fun H h t _ i j ne => by
      dsimp only
      rw [jump (simple_rows h) i j ne,shared_count h,t i j ne];simp [rows])
  norm_num at z
  exact z

/-- Among signed matrices with the same `d`, table `v` and row size `r`, at least one of the two
readouts identifies `G`: the plain count bit, or the closed count bit. By
`recoding` and `closed_rule` they work when `bit (v 1) != bit (v (-1))`, respectively
`bit (v 1 + 2) != bit (v (-1))`; if the first fails, `bit (v 1) = bit (v (-1))` and adding 2
flips the bit, so the second holds. -/
theorem one_of_two (g : Signed G d) (tab : hasTable G v) (reg : regular G r) :
    complete G d v r (fun H i j => bit (count H i j)) ∨
    complete G d v r (fun H i j => bit (shared (close (rows H)) i j)) := by
  rw [recoding g tab reg bit,closed_rule g tab reg bit]
  -- if the plain bit separates the levels take the left; otherwise the closed bit does
  by_cases e : bit (v 1) = bit (v (-1))
  · right; rw [← e]
    generalize v 1 = n
    unfold bit
    by_cases a : n % 4 < 2 <;> simp [a,show (n + 2) % 4 < 2 ↔ ¬ n % 4 < 2 by omega]
  exact .inl e

/-- For type A on `n >= 4` letters, the readout "closed count is 1" identifies the Gram matrix
among signed matrices on the same indices with `d = 2`, the type A count table and row size
`2*(n-2)`. The counts at the two signed levels are `n-3` and `1`, so the closed counts are `n-1`
and `1`, which differ because `n >= 4`. At `n = 4` both plain counts are 1, so the plain count
cannot work there. -/
theorem all_A {X : Type*} [Fintype X] [DecidableEq X] (n : 4 ≤ Fintype.card X) :
    complete (A.gram (X := X)) 2 (A.table (Fintype.card X)) (2*(Fintype.card X-2))
      (fun H i j => decide (shared (close (rows H)) i j = 1)) := by
  rw [closed_rule (A.signed n) (fun i j ne => (A.catalog i j ne).2) A.degree
    (fun c => decide (c = 1))]
  -- evaluate the table at the two signed levels: `n-3+2 = n-1` against `1`; `omega` uses `n >= 4`
  norm_num [A.table]
  omega

end Recon
