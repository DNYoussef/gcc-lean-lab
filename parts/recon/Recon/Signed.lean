import Mathlib

/-! Intrinsic reconstruction. Gram entries are scaled to ±1 on
the two signed relations. The diagonal magnitude may exceed 1.

What this file proves, in plain words. A "Gram matrix" here is any table `G i j` of real numbers
indexed by a type `I` (the entry stands for the inner product of vector `i` and vector `j`).
`Signed G d` says that `G` looks like the Gram matrix of a configuration closed under negation: the
diagonal is `d > 1`; `G` is symmetric; every off-diagonal entry is `-d`, `-1`, `0` or `1`; every
index has an "opposite" whose row is the negative of its row; two distinct indices that are not
opposite have a common index at level 1 (`meet`); and some pair is at level 1 (`live`). The type A
roots (`Recon.A`, `d = 2`) and the 240 roots of E8, scaled to unit length and with inner products
doubled (`Recon.Eight`, `d = 2`), are examples. A readout `f : R -> T` is applied to the entries.
The main theorem `classification` says: `f` identifies `G` (every signed `H` with the same `d` and
the same `f`-values off the diagonal equals `G`) if and only if `f 1 != f (-1)`, that is, if and
only if `f` tells the two signed levels apart. The "if" half is `restore`, the "only if" half
`obstruction`.

Idea of the argument. If `f 1 = f (-1)`, take a pair at level 1, `G i k = 1`, and the opposite
`j` of `i`. Exchanging the two indices `i` and `j` negates an entry exactly when one of its two
indices is in `{i, j}` and the other is not; entries with both or neither index in the pair are
unchanged. The negated entries are `0` or at level `1` or `-1` (an entry `-d` cannot occur there),
so `f` gives the same value, and the new matrix is again signed (`relabel`), but it differs from `G`
at `(i, k)`, where `1` becomes `-1` (`obstruction`). If `f 1 != f (-1)`,
choose a signed level `t` with `f 0 != f t`. Then `f` shows which pairs are at level `t`, together
with the opposite pairs when `f (-d) = f t` (`select`). Two indices are opposite exactly when they
have no common neighbour in that graph (`absent`, which uses `meet`). So the opposite pairs agree
for `G` and `H`, hence so do the pairs at level `t`, and the opposite `k` of `i`, whose entries are
`G k j = - G i j`, settles the sign of the remaining entries (`restore`).

Route compared with the literature. In a configuration closed under negation, exchanging the two
labels `i` and `j` of an opposite pair replaces both of their vectors by their negatives. Switching
a vertex set of a graph corresponds to replacing the vectors of that set by their antipodes, which
flips exactly the inner products between the set and its complement [Nozaki2009] (Section 2.1, HTML
version read), negating the entries across the cut. Exchanging the opposite pair `i`, `j` is the
same sign change on the pair `{i, j}`: the entry of the pair itself and the diagonal are unchanged,
and a crossing entry of 0 stays 0, so the level-1 contact graph changes only at the crossing
edges. We did not find
the classification of which readouts of the entries identify a signed matrix in the sources
consulted, and we read no published proof of it.

References.
[Nozaki2009] H. Nozaki, "Geometrical approach to Seidel's switching for strongly regular graphs",
arXiv:0909.2603, 2009.
-/
noncomputable section
namespace Recon
variable {I T : Type*}
/-- `Gram I` is the type of real tables `G i j` indexed by pairs of elements of `I`. The predicate
`Signed G d` imposes the entry restrictions; no vectors are required. -/
abbrev Gram (I : Type*) := I → I → ℝ
/-- `G` is signed with diagonal `d`: `d > 1`; the diagonal is `d`; `G` is symmetric; off the diagonal
every entry is `-d`, `-1`, `0` or `1` (`levels`); every `i` has an opposite `j` with
`G j k = - G i k` for all `k` (`flip`); two distinct indices whose entry is not `-d` have a common
index at level 1 (`meet`); and some pair is at level 1 (`live`). -/
structure Signed (G : Gram I) (d : ℝ) : Prop where
  big : 1 < d
  diag : ∀ i, G i i = d
  sym : ∀ i j, G i j = G j i
  levels : ∀ i j, i ≠ j → G i j = -d ∨ G i j = -1 ∨ G i j = 0 ∨ G i j = 1
  flip : ∀ i, ∃ j, ∀ k, G j k = -G i k
  meet : ∀ i j, i ≠ j → G i j ≠ -d → ∃ k, G i k = 1 ∧ G j k = 1
  live : ∃ i j, G i j = 1

/-- `f` applied to the entries of `G` and `H` gives the same value on every pair of distinct
indices. -/
def agree (G H : Gram I) (f : ℝ → T) :=
  ∀ i j, i ≠ j → f (G i j) = f (H i j)
/-- The readout `f` identifies `G`: every signed `H` (same `d`) that `f` cannot tell from `G` off the
diagonal is equal to `G`. -/
def identifies (G : Gram I) (d : ℝ) (f : ℝ → T) :=
  ∀ H, Signed H d → agree G H f → G = H

variable {G H : Gram I} {d : ℝ} (g : Signed G d) (h : Signed H d)
include g
/-- In a signed matrix an entry equals the diagonal value `d` only on the diagonal: off the
diagonal the entries are `-d, -1, 0, 1`, and none of these is `d` because `d > 1`. -/
theorem diagonal (i j : I) : G i j = d ↔ i = j := by
  have b := g.big
  constructor
  -- forward: for `i != j` the entry is one of `-d, -1, 0, 1`; `linarith` checks each is not `d`
  · intro e
    by_contra ne
    rcases g.levels i j ne with a|a|a|a <;> linarith
  · rintro rfl; exact g.diag _

/-- `i` and `j` are opposite (`G i j = -d`) exactly when the row of `j` is the negative of the row
of `i`. Forward: the opposite `l` that `flip` provides has `G l j = d`, so `l = j`. Backward:
`G i j = G j i = - G i i = -d`. -/
theorem opposite (i j : I) : G i j = -d ↔ ∀ k, G j k = -G i k := by
  constructor
  · intro e
    -- `flip` gives some `l` whose row is minus the row of `i`; it equals `j`, since
    -- `G l j = - G i j = d` and an entry equal to `d` forces equal indices (`diagonal`)
    obtain ⟨l,a⟩ := g.flip i
    have z : l = j := (diagonal g _ _).mp (by rw [a,e,neg_neg])
    exact z ▸ a
  · intro e
    -- use the hypothesis at `k = i`: `G j i = - G i i = -d`
    rw [g.sym,e,g.diag]

/-- The graph used to read a signed matrix through a readout: `i` and `j` are joined if `G i j`
is at the signed level `t`, or if `G i j = -d` (an opposite pair) and the flag `extra` holds. -/
def edge (G : Gram I) (d t : ℝ) (extra : Prop) (i j : I) :=
  G i j = t ∨ (G i j = -d ∧ extra)

/-- Two distinct indices are opposite exactly when they have no common neighbour in the graph
`edge` (level `t = 1` or `-1`). If they are opposite, the row of `j` is minus that of `i`, so a
common neighbour `k` would need `t = -t`, `t = d` or `d = -d`, all false. If they are not
opposite, `meet` supplies a common index at level 1, and for `t = -1` the opposite of that index
is at level -1 from both. -/
theorem absent {t : ℝ} (ht : t = 1 ∨ t = -1) (extra : Prop) (i j : I) (ij : i ≠ j) :
    G i j = -d ↔ ¬ ∃ k, edge G d t extra i k ∧ edge G d t extra j k := by
  have b := g.big
  constructor
  -- forward: assume `i`, `j` opposite and a common neighbour `k`, and reach a contradiction
  · rintro e ⟨k,a,c⟩
    unfold edge at a c
    -- the row of `j` is minus the row of `i`, so the entry of `j` at `k` is minus that of `i`
    rw [(opposite g i j).mp e] at c
    -- `G i k` is `t` or `-d`, and minus it is `t` or `-d`; each of the four combinations says
    -- `t = -t`, `t = d` (twice) or `d = -d`, all false since `t` is 1 or -1 and `d > 1`
    rcases ht with rfl|rfl <;> rcases a with a|⟨a,_⟩ <;> rcases c with c|⟨c,_⟩ <;> linarith
  -- backward: if `i`, `j` are not opposite, `meet` gives a common index at level 1
  · intro no
    by_contra bad
    obtain ⟨k,a,c⟩ := g.meet i j ij bad
    apply no
    -- `t = 1`: that index is the common neighbour. `t = -1`: take the opposite `l` of it, whose
    -- entries with `i` and `j` are -1
    rcases ht with rfl|rfl
    · exact ⟨k,.inl a,.inl c⟩
    obtain ⟨l,e⟩ := g.flip k
    exact ⟨l,.inl (by rw [g.sym,e,g.sym k,a]),.inl (by rw [g.sym,e,g.sym k,c])⟩

/-- The graph `edge` is visible through `f`: if `f 1 != f (-1)`, `t` is a signed level and
`f 0 != f t`, then `i` and `j` are joined exactly when `i != j` and `f (G i j) = f t`. Level `t`
has the value `f t`; the other signed level and level 0 do not; and level `-d` is joined exactly
when the flag `f (-d) = f t` says so. -/
theorem select (f : ℝ → T) (sep : f 1 ≠ f (-1)) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (nz : f 0 ≠ f t) (i j : I) :
    edge G d t (f (-d) = f t) i j ↔ i ≠ j ∧ f (G i j) = f t := by
  have b := g.big
  -- on the diagonal `G i i = d` is neither `t` nor `-d`, so there is no edge, and `i != j` fails
  by_cases ij : i = j
  · subst j; rw [edge,g.diag]; rcases ht with rfl|rfl <;> simp [show d ≠ -d by linarith,
      show d ≠ 1 by linarith,show d ≠ -1 by linarith]
  -- off the diagonal, `-d` differs from `1`, `-1` and `0` because `d > 1`
  rw [and_iff_right ij]
  have x : -d ≠ 1 := by linarith
  have y : -d ≠ -1 := by linarith
  have z : -d ≠ 0 := by linarith
  -- go through the four levels of `G i j`; `norm_num` decides each case from `sep` (`f 1 != f (-1)`),
  -- `nz` (`f 0 != f t`) and the distinctness of `-d` from `1`, `-1`, `0`
  rcases g.levels i j ij with e|e|e|e <;> rw [edge,e] <;> rcases ht with rfl|rfl <;>
    norm_num [nz,sep,Ne.symm sep,x,y,z,Ne.symm x,Ne.symm y,Ne.symm z]

include h in
/-- For signed `G` and `H` with the same diagonal value `d`: if `f 1 != f (-1)` and `f` cannot tell
`G` from `H` off the diagonal, then `G = H`. The
readout shows the graph `edge` (`select`); that graph determines the opposite pairs (`absent`),
then the pairs at level `t`, and the opposite `k` of `i`, with `G k j = - G i j`, fixes the sign
of every remaining entry. -/
theorem restore (f : ℝ → T) (sep : f 1 ≠ f (-1)) (same : agree G H f) : G = H := by
  -- choose a signed level `t` whose value differs from that of level 0: if `f 0 = f 1` take
  -- `t = -1` (`f (-1) != f 1`), otherwise `t = 1`
  obtain ⟨t,ht,nz⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ f 0 ≠ f t := by
    by_cases a : f 0 = f 1
    · exact ⟨-1,.inr rfl,fun u => sep (a.symm.trans u)⟩
    exact ⟨1,.inl rfl,a⟩
  -- `ex` is the flag saying that opposite pairs are counted among the edges
  let ex := f (-d) = f t
  -- the edges are read off the `f`-values (`select`), so `G` and `H` have the same edges
  have edges (i j : I) : edge G d t ex i j ↔ edge H d t ex i j := by
    rw [select g f sep ht nz,select h f sep ht nz]
    by_cases a : i = j
    · simp [a]
    rw [same i j a]
  have b := g.big
  -- opposite pairs agree: they are the pairs with no common neighbour (`absent`)
  have anti (i j : I) : G i j = -d ↔ H i j = -d := by
    by_cases a : i = j
    · rw [a,g.diag,h.diag]
    rw [absent g ht ex i j a,absent h ht ex i j a]
    simp only [edges]
  -- pairs at level `t` agree: away from the opposite pairs an edge means `G i j = t`
  have sign (i j : I) : G i j = t ↔ H i j = t := by
    by_cases a : G i j = -d
    · rw [a,(anti i j).mp a]
    simpa only [edge,iff_false_intro a,iff_false_intro (mt (anti i j).mpr a),false_and,or_false]
      using edges i j
  -- compare the entries. The diagonal is `d` for both. Otherwise `k` is the opposite of `i` in `G`
  -- (and in `H`), so the entries at `(k, j)` are the negatives of those at `(i, j)`
  funext i j
  by_cases ij : i = j
  · rw [ij,g.diag,h.diag]
  obtain ⟨k,hk⟩ := g.flip i
  have l := (opposite h i k).mp ((anti i k).mp ((opposite g i k).mpr hk))
  have u := sign i j
  have v := sign k j
  rw [hk,l] at v
  have w := anti i j
  -- `u`, `v`, `w` say that the tests `G i j = t`, `-G i j = t` (level `-t` at `(i, j)`, read at the
  -- opposite row `k`) and `G i j = -d` give the same answer for `G` and `H`. Since `t` is 1 or -1 and
  -- `d > 1`, these single out `t`, `-t` and `-d`; an entry passing none of them is 0. The tactics
  -- check this for both choices of `t` and every pair of levels of `G i j` and `H i j`
  have d1 : Ne d (1) := by linarith
  have d2 : Ne d (-1) := by linarith
  have d0 : Ne d (0) := by linarith
  rcases g.levels i j ij with a|a|a|a <;> rcases h.levels i j ij with c|c|c|c <;>
    rcases ht with rfl|rfl <;> (try norm_num [a,c,d1,d2,d0] at u v w) <;>
    (try norm_num [a,c,d1,d2,d0]) <;> grind

/-- Rename the indices of `G` by `sigma`: the new entry at `(a, b)` is `G (sigma a) (sigma b)`. -/
def permute (G : Gram I) (σ : Equiv.Perm I) : Gram I := fun a b => G (σ a) (σ b)

/-- Renaming the indices of a signed matrix by a permutation gives a signed matrix. The diagonal,
symmetry and levels carry over (a permutation keeps distinct indices distinct), and the opposite,
the common index and the level-1 pair are carried over by `sigma.symm`. -/
theorem relabel (σ : Equiv.Perm I) : Signed (permute G σ) d := by
  -- the bound on `d` is unchanged and the diagonal and symmetry laws follow by substitution; the
  -- levels law uses that `sigma` keeps distinct indices distinct; the last three fields come below
  refine ⟨g.big,fun i => g.diag _,fun i j => g.sym _ _,fun i j e => g.levels _ _ (σ.injective.ne e),?_,?_,?_⟩
  -- opposite of `i`: `sigma.symm` of the opposite of `sigma i`
  · intro i
    obtain ⟨j,e⟩ := g.flip (σ i)
    exact ⟨σ.symm j,fun k => by simp [permute,e]⟩
  -- common index of `i`, `j`: `sigma.symm` of a common index of `sigma i`, `sigma j`
  · intro i j ne a
    obtain ⟨k,x,y⟩ := g.meet _ _ (σ.injective.ne ne) a
    exact ⟨σ.symm k,by simp [permute,x,y]⟩
  -- a level-1 pair of the new matrix: pull back a level-1 pair of `G` by `sigma.symm`
  obtain ⟨i,j,e⟩ := g.live
  exact ⟨σ.symm i,σ.symm j,by simp [permute,e]⟩

/-- If `f 1 = f (-1)`, there is a permutation `sigma` such that `permute G sigma` has the same
`f`-values as `G` off the diagonal but differs from `G`. Take a level-1 pair `(i, k)` and the
opposite `j` of `i`, and exchange `i` and `j`: every entry is kept or negated, an entry `-d`
cannot be negated (that would give `d` off the diagonal), negation exchanges levels `1` and `-1`,
where `f` agrees by hypothesis, and it fixes level `0`. At `(i, k)` the entry `1` becomes `-1`. -/
theorem obstruction (f : ℝ → T) (loss : f 1 = f (-1)) :
    ∃ σ : Equiv.Perm I, agree G (permute G σ) f ∧ G ≠ permute G σ := by
  classical
  -- take a level-1 pair `(i, k)` and the opposite `j` of `i`; the permutation exchanges `i` and `j`
  obtain ⟨i,k,ik⟩ := g.live
  obtain ⟨j,e⟩ := g.flip i
  have b := g.big
  -- `k` is not `i` (else the entry would be `d`) and not `j` (else it would be `-d`)
  have ki : k ≠ i := by intro a; rw [a,g.diag] at ik; linarith
  have kj : k ≠ j := by intro a; rw [a,(opposite g i j).mpr e] at ik; linarith
  let σ := Equiv.swap i j
  refine ⟨σ,?_,?_⟩
  -- first claim: same `f`-values. The row of `i` and the row of `j` are negatives of each other, so
  -- for every index `a`, row `sigma a` is row `a` or minus row `a` (`signs`)
  · have signs (a : I) : (∀ x, G (σ a) x = G a x) ∨ (∀ x, G (σ a) x = -G a x) := by
      by_cases ai : a = i
      · subst a; right; intro x; simp [σ,e]
      by_cases aj : a = j
      · subst a; right; intro x; simp [σ,e]
      left; intro x; simp [σ,Equiv.swap_apply_of_ne_of_ne ai aj]
    -- by `signs` and symmetry each entry of the permuted matrix is the old entry or its negative
    intro a c ne
    have choices : permute G σ a c = G a c ∨ permute G σ a c = -G a c := by
      unfold permute
      rcases signs a with x|x <;> rcases signs c with y|y <;>
        rw [x,g.sym a,y,g.sym c] <;> simp
    -- if kept, nothing to show. If negated, an old entry `-d` would become `d` off the diagonal, which
    -- `diagonal` forbids (`relabel` makes the permuted matrix signed); levels `1` and `-1` are
    -- exchanged, where `f` agrees by `loss`, and level 0 is fixed (`-0 = 0`), which `simp` checks
    rcases choices with z|z
    · rw [z]
    rw [z]
    rcases g.levels a c ne with u|u|u|u
    · have bad := (diagonal (relabel g σ) a c).mp (by rw [z,u,neg_neg])
      exact (ne bad).elim
    all_goals rw [u]; simp [loss]
  -- second claim: at `(i, k)` the old entry is `1`, while the new one is `G j k = - G i k = -1`
  · intro eq
    have w := congrFun (congrFun eq i) k
    norm_num [permute,σ,Equiv.swap_apply_of_ne_of_ne ki kj,e,ik] at w

/-- A readout `f` of the entries identifies a signed matrix `G` exactly when `f 1 != f (-1)`:
`f` must tell the two signed levels apart. -/
theorem classification (f : ℝ → T) : identifies G d f ↔ f 1 ≠ f (-1) := by
  -- if `f` merged the two levels, `obstruction` would give a signed matrix (`relabel`) with the same
  -- `f`-values but different from `G`, contradicting `ok`; the converse is `restore`
  refine ⟨fun ok loss => ?_,fun sep H h e => restore g h f sep e⟩
  obtain ⟨σ,s,bad⟩ := obstruction g f loss
  exact bad (ok _ (relabel g σ) s)

end Recon
