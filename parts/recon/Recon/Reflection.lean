import Recon.Repair

/-!
References. `reflected` asks that the family be closed under the reflections
j -> j - <i, j> i, as roots of squared length 2 are in a simply laced root
system (see Humphreys, cited in Recon/Roots.lean; catalogue entry only, text not read).

What this file proves, in plain words. Take a signed matrix `G` with `d = 2` that is "reflected":
for every `i`, `j` there is an index `k` whose row is the row of `j` minus `G i j` times the row of
`i` (the reflection of `j` in `i`, as in a simply laced root system). Then for `i != j` the number
of closed rows containing both `i` and `j` equals 1 exactly when `G i j = -1` (`singleton`). So
the readout "the closed count is 1" identifies `G` among reflected signed matrices
(`reflected_restore`), with no table of counts and no regularity hypothesis.

Idea of the argument. By `jump` (`Recon.Repair`) and `shared_count` the closed count is
`count G i j`, plus 2 on edges. On an edge it is at least 2. Off an edge it is `count G i j`. If
`G i j = -1`, the reflection `k` of `j` in `i` has row `row j + row i`; its entries at `i` and `j`
are `2 - 1 = 1`, so it is a common neighbour, and it is the only one: a common neighbour `l` has
`G k l = 1 + 1 = 2`, and the entry 2 occurs only on the diagonal. Conversely, a
closed count of 1 rules out adjacency (an edge gives at least 2), so the plain count is 1, with a
unique common neighbour `k`. The pair is not opposite (opposite rows have no common neighbour) and
not at level 1. If `G i j = 0`, reflecting `k` in `i`, then in `j`, and taking the opposite gives
the row `row i + row j - row k`. Its entries at `i` and `j` are `2 + 0 - 1 = 1`, and its entry at
`k` is `1 + 1 - 2 = 0`, so it is a common neighbour different from `k`, a contradiction. Only
level `-1` remains.

Route compared with the literature. [Humphreys1990] is cited as the standard reference for root
systems and reflections (catalogue entry only). We did not find `singleton` or `reflected_restore`
stated in the sources consulted; no search targeted the reflection criterion itself, and we read
no published proof to compare with.

References.
[Humphreys1990] J. E. Humphreys, "Reflection Groups and Coxeter Groups", Cambridge University
Press, 1990, doi:10.1017/CBO9780511623646.
-/
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I : Type*} [Fintype I] [DecidableEq I] {G H : Gram I}
/-- The family is closed under reflection: for all `i`, `j` some index `k` has
`G k l = G j l - G i j * G i l` for every column `l`, so the row of `k` is the row of `j` minus
`G i j` times the row of `i`. For roots of squared length 2 this is the list of inner products of
the reflected vector `j - <i, j> i` with all the roots. -/
def reflected (G : Gram I) := ∀ i j, ∃ k, ∀ l, G k l = G j l - G i j * G i l
/-- For a signed `G` with `d = 2` that is reflected and `i != j`, the number of closed rows
containing both `i` and `j` is 1 exactly when `G i j = -1`. -/
theorem singleton (g : Signed G 2) (r : reflected G) (i j : I) (ne : i ≠ j) :
    shared (close (rows G)) i j = 1 ↔ G i j = -1 := by
  -- the closed count is `count G i j`, plus 2 if `i` and `j` are adjacent (`jump`, `shared_count`)
  rw [jump (simple_rows g) i j ne,shared_count g]
  -- adjacent: the closed count is at least 2, so it is not 1, and `G i j = 1` is not `-1` either
  by_cases e : G i j = 1
  · rw [if_pos (by simp [rows,e] : j ∈ rows G i),e]; norm_num; omega
  -- not adjacent: the closed count is `count G i j`, the number of common neighbours; show this is 1
  -- exactly when `G i j = -1`
  rw [if_neg (by simp [rows,e] : j ∉ rows G i),add_zero,count,card_eq_one]
  constructor
  · rintro ⟨k,h⟩
    -- `f`: an index is a common neighbour of `i`, `j` exactly when it equals `k`
    have f (l : I) : G i l = 1 ∧ G j l = 1 ↔ l = k := by
      have z := Finset.ext_iff.mp h l
      simpa using z
    obtain ⟨a,b⟩ := (f k).mpr rfl
    -- levels of `G i j`: `-d` is impossible (an opposite pair has no common neighbour), `-1` is the
    -- goal, `1` was excluded above, and level 0 is excluded by the reflections below
    rcases g.levels i j ne with t|t|t|t
    · rw [(opposite g i j).mp t,a] at b; norm_num at b
    · exact t
    -- level 0: reflect `k` in `i` to get `l` (row `k - i`), then `l` in `j` to get `m` (row
    -- `k - i - j`); the opposite `w` of `m` has row `i + j - k`, so it is a second common neighbour
    -- unless `w = k`, but its inner product with `k` is 0, not 2: contradiction
    · obtain ⟨l,u⟩ := r i k
      obtain ⟨m,v⟩ := r j l
      obtain ⟨w,z⟩ := g.flip m
      have q : G j l = 1 := by rw [g.sym,u,a,t,g.sym k,b];norm_num
      have wk : w = k := (f w).mp (by
        constructor
        · rw [g.sym,z,v,q,u,a,g.sym j i,t,g.diag,g.sym k,a];norm_num
        · rw [g.sym,z,v,q,u,a,t,g.diag,g.sym k,b];norm_num)
      have y := z k
      rw [wk,v,q,u,a,b,g.diag] at y
      norm_num at y
    · contradiction
  -- backward: if `G i j = -1`, the reflection `k` of `j` in `i` (row `row j + row i`) is the unique
  -- common neighbour
  · intro t
    obtain ⟨k,z⟩ := r i j
    refine ⟨k,?_⟩
    ext l
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨a,b⟩
      exact ((diagonal g k l).mp (by rw [z,a,b,t];norm_num)).symm
    · rintro rfl
      constructor
      · rw [g.sym,z,g.diag,g.sym j i,t]; norm_num
      · rw [g.sym,z,g.diag,t];norm_num

/-- Two reflected signed matrices (`d = 2`) on the same indices that have the same pairs with closed
count 1 are equal: by `singleton` those pairs are the pairs at level -1, and `restore` recovers the
matrix from the level-`-1` relation. -/
theorem reflected_restore (g : Signed G 2) (h : Signed H 2) (r : reflected G) (s : reflected H)
    (same : ∀ i j, i ≠ j → (shared (close (rows G)) i j = 1 ↔
        shared (close (rows H)) i j = 1)) : G = H := by
  apply restore g h (fun t => t = -1) (by norm_num)
  intro i j ne
  exact propext (((singleton g r i j ne).symm.trans (same i j ne)).trans (singleton h s i j ne))
end Recon
