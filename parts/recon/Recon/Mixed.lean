import Recon.Repair

/-! Sensors that can split the zero-inner-product class.

What this file proves, in plain words. `Recon.Counts.recoding` assumes a fixed table giving
the count at each off-diagonal level. Here the label `label f G i j = f (count G i j)` is
still `f` of the common-contact count, but different level-0 pairs (`G i j = 0`) can receive
different labels, subject to the `Stable` condition: label `p` on every level-1 pair, label
`m` on every level `-1` pair, and, on a level-0 pair `(i, j)`, the label does not change
when `i` is replaced by its opposite `k`. The main theorem `criterion` says: among signed
matrices on the same indices with the same `d`, `f`, `p`, `m`, a stable signed matrix `G` is
identified by its labels on distinct pairs iff `p != m` and every stable comparison matrix
with the same labels has the same opposite pairs.

Idea of the argument. If `p = m`, swapping an index with its opposite keeps all off-diagonal
labels and changes a level-1 entry to -1 (`swap`). If `p != m`, take distinct, non-opposite
indices `i, j` and the opposite `k` of `i`. At level 1 the labels at `(i, j)` and `(k, j)`
are `p` and `m`. At level -1 the label at `(i, j)` is `m`, not `p`. At level 0 the two
labels are equal, so they cannot be `p` and `m` (`recover`, inner step `pos`). So the
level-1 pairs are determined once the opposite pairs are, and `restore` finishes
(`unique_antipodes`).

Route compared with the literature. We did not find this classification stated in the sources
consulted, and we read no published proof to compare with; no outside source is cited for this
file. -/
noncomputable section
namespace Recon.Mixed
open Finset
variable {I T : Type*} [Fintype I] {G H : Gram I} {d : ℝ}

/-- The label of the pair `(i, j)`: the recoding `f` applied to the common-contact count. -/
def label (f : ℕ → T) (G : Gram I) (i j : I) := f (count G i j)
/-- The labels of `G` and `H` agree on every pair of distinct indices. -/
def same (f : ℕ → T) (G H : Gram I) :=
  ∀ i j, i ≠ j → label f G i j = label f H i j

/-- The two signed readings are fixed: label `p` on every level-1 pair and `m` on every level
`-1` pair. Orthogonal readings can vary
from pair to pair but are invariant on replacing one endpoint by its opposite: if `G i j = 0` and
`k` is the opposite of `i` (`G i k = -d`), then the labels at `(i, j)` and `(k, j)` agree. -/
structure Stable (G : Gram I) (d : ℝ) (f : ℕ → T) (p m : T) : Prop where
  pos : ∀ i j, G i j = 1 → label f G i j = p
  neg : ∀ i j, G i j = -1 → label f G i j = m
  zero : ∀ i j k, G i j = 0 → G i k = -d → label f G i j = label f G k j

variable {f : ℕ → T} {p m : T}
/-- The labels are symmetric, since the count is symmetric in its two indices. -/
theorem lsym (f : ℕ → T) (G : Gram I) (i j : I) : label f G i j = label f G j i := by
  simp only [label,count,and_comm]

/-- Let `G` and `H` be signed with the same diagonal `d` and stable for the same recoding `f` and labels
`p`, `m`, with `p != m`. If their labels agree on distinct pairs and their opposite pairs coincide,
then `G = H`. The inner step `pos` shows that for distinct, non-opposite indices `i, j` and the
opposite `k` of `i`, level 1 holds iff the label at `(i, j)` is `p` and the label at `(k, j)` is
`m`; hence the level-1 pairs of `G` and `H` coincide, and `restore` of `Recon.Signed` finishes. -/
theorem recover (g : Signed G d) (h : Signed H d) (a : Stable G d f p m)
    (b : Stable H d f p m) (sep : p ≠ m) (eq : same f G H)
    (anti : ∀ i j, G i j = -d ↔ H i j = -d) : G = H := by
  have pos (A : Gram I) (u : Signed A d) (s : Stable A d f p m)
      (i j k : I) (ne : i ≠ j) (nk : A i j ≠ -d) (ik : A i k = -d) :
      A i j = 1 ↔ label f A i j = p ∧ label f A k j = m := by
    -- `k` is opposite to `i`, so the row of `k` is the negative of the row of `i`
    have e := (opposite u i k).mp ik j
    -- four levels of the pair `(i, j)`: -d is excluded, then -1, 0, 1
    rcases u.levels i j ne with t|t|t|t
    · exact (nk t).elim
    -- level -1: the label is `m`, which is not `p`, so the right side is false
    · rw [s.neg i j t];norm_num [t,Ne.symm sep]
    -- level 0: the labels at `(i, j)` and `(k, j)` are equal, so they cannot be `p` and `m`
    · rw [s.zero i j k t ik,t]
      exact iff_of_false (by norm_num) (fun z => sep (z.1.symm.trans z.2))
    -- level 1: the label at `(i, j)` is `p`, and `A k j = -A i j = -1` gives label `m` at `(k, j)`
    exact iff_of_true t ⟨s.pos i j t,s.neg k j (by rw [e,t])⟩
  have plus (i j : I) : G i j = 1 ↔ H i j = 1 := by
    -- on the diagonal both are false
    by_cases ne : i = j
    · rw [ne,g.diag,h.diag]
    -- if the pair is opposite in `G` it is in `H` (the hypothesis `anti`), and neither is level 1
    by_cases nk : G i j = -d
    · rw [nk,(anti i j).mp nk]
    -- otherwise take the opposite `k` of `i`, which is also opposite in `H`; since `j` is not opposite
    -- to `i`,
    -- `k != j`, so label agreement applies at both `(i, j)` and `(k, j)`, and `pos` gives the same
    -- answer
    -- for `G` and `H`
    obtain ⟨k,z⟩ := g.flip i
    have ik := (opposite g i k).mpr z
    have kj : k ≠ j := by rintro rfl; contradiction
    rw [pos G g a i j k ne nk ik,pos H h b i j k ne (mt (anti i j).mpr nk) ((anti i k).mp ik),
      eq i j ne,eq k j kj]
  -- apply `restore` with the readout that asks whether an entry equals 1; it separates 1 from -1, and
  -- `plus` gives agreement of that readout
  apply restore g h (fun x => x = 1) (by norm_num)
  exact fun i j _ => propext (plus i j)

/-- Assume `p != m`. Among stable signed matrices (same `d`, `f`, `p`, `m`), agreement of all
off-diagonal labels identifies `G` iff it forces the same opposite pairs: the first statement is the
identification, the second says every stable signed `H` with the same labels has the same opposite
pairs. One direction is trivial (`G = H` gives the same opposite pairs); the other is `recover`. -/
theorem unique_antipodes (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m) :
    (∀ H, Signed H d → Stable H d f p m → same f G H → G = H) ↔
    (∀ H, Signed H d → Stable H d f p m → same f G H →
      ∀ i j, G i j = -d ↔ H i j = -d) := by
  constructor
  · intro ok H h b e; rw [ok H h b e];simp
  · exact fun ok H h b e => recover g h a b sep e (ok H h b e)

/-- Relabelling the indices by a permutation keeps stability: the labels of the permuted matrix
at `(i, j)` are the labels of `G` at `(sigma i, sigma j)` (`perm_count`). -/
theorem perm_stable (a : Stable G d f p m) (σ : Equiv.Perm I) :
    Stable (permute G σ) d f p m := by
  have e (i j : I) : label f (permute G σ) i j = label f G (σ i) (σ j) := by
    rw [label,perm_count];rfl
  exact ⟨fun i j t => (e i j).trans (a.pos _ _ t),
    fun i j t => (e i j).trans (a.neg _ _ t),
    fun i j k t u => (e i j).trans ((a.zero _ _ _ t u).trans (e k j).symm)⟩

/-- If `p = m`: take a level-1 pair `(i, k)` and swap `i` with its opposite `j`. The swap keeps `k`
fixed and changes the entry at `(i, k)` from 1 to -1, so the matrix changes, while all labels on
distinct pairs are preserved. For `l` different from `i, j` the labels at `(i, l)` and `(j, l)`
agree: at level -1 or 1 they are `m` and `p` (equal since `p = m`), at level 0 they agree by
`Stable.zero`. -/
theorem swap (g : Signed G d) (a : Stable G d f p m) (loss : p = m) :
    ∃ σ : Equiv.Perm I, same f G (permute G σ) ∧ G ≠ permute G σ := by
  classical
  -- take a level-1 pair `(i, k)` (`live`) and the opposite `j` of `i`
  obtain ⟨i,k,ik⟩ := g.live
  obtain ⟨j,e⟩ := g.flip i
  have ij := (opposite g i j).mpr e
  have b := g.big
  have ki : k ≠ i := by intro z; rw [z,g.diag] at ik;linarith
  have kj : k ≠ j := by intro z; rw [z,ij] at ik;linarith
  have change (l : I) (li : l ≠ i) (lj : l ≠ j) : label f G i l = label f G j l := by
    -- by the level of `(i, l)`: -d is impossible (it would make `l = j`), -1 and 1 give labels
    -- `m` and `p`, equal since `p = m`, and 0 uses the zero condition
    rcases g.levels i l li.symm with t|t|t|t
    · exact (lj ((diagonal g l j).mp (by rw [g.sym,e,t,neg_neg]))).elim
    · rw [a.neg i l t,a.pos j l (by rw [e,t];norm_num),loss]
    · exact a.zero i l j t ij
    rw [a.pos i l t,a.neg j l (by rw [e,t]),loss]
  let σ := Equiv.swap i j
  refine ⟨σ,?_,?_⟩
  · intro x y ne
    have z : label f (permute G σ) x y = label f G (σ x) (σ y) := by rw [label,perm_count];rfl
    rw [z]
    have c (l : I) (li : l ≠ i) (lj : l ≠ j) : label f G l i = label f G l j :=
      (lsym _ _ _ _).trans ((change l li lj).trans (lsym _ _ _ _))
    have w := lsym f G i j
    have diff : i ≠ j := by intro u; rw [u,g.diag] at ij;linarith
    simp only [σ,Equiv.swap_apply_def]
    -- if neither endpoint is swapped the label is unchanged; if exactly one is, use `change` or its
    -- symmetric form; if both are, the pair is `(i, j)` or `(j, i)` and label symmetry gives equality
    split_ifs <;> grind
  -- the matrices differ at `(i, k)`: `G i k = 1`, while the permuted entry is `G j k = -1`
  · intro eq
    have w := congrFun (congrFun eq i) k
    norm_num [permute,σ,Equiv.swap_apply_of_ne_of_ne ki kj,e,ik] at w

/-- Among signed matrices on the same indices with the same `d`, `f`, `p` and `m`, the off-diagonal
labels of a stable matrix `G` identify it exactly when `p != m` and every stable comparison matrix
with those labels has the same opposite pairs. If `p = m` identification fails by `swap`; if `p !=
m`, `unique_antipodes` turns identification into determination of the opposite pairs. -/
theorem criterion (g : Signed G d) (a : Stable G d f p m) :
    (∀ H, Signed H d → Stable H d f p m → same f G H → G = H) ↔
    p ≠ m ∧ (∀ H, Signed H d → Stable H d f p m → same f G H →
      ∀ i j, G i j = -d ↔ H i j = -d) := by
  constructor
  · intro ok
    have sep : p ≠ m := by
      intro loss
      obtain ⟨σ,s,bad⟩ := swap g a loss
      exact bad (ok _ (relabel g σ) (perm_stable a σ) s)
    exact ⟨sep,(unique_antipodes g a sep).mp ok⟩
  exact fun e => (unique_antipodes g a e.1).mpr e.2

end Recon.Mixed
