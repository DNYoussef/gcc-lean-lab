import Recon.Mixed
/-!
What this file proves, in plain words. A label is the common-neighbour count recoded by `f`:
`label f G i j = f (count G i j)`. `Stable` fixes the label `p` at level 1 and `m` at level -1,
and keeps the label of a level-0 pair unchanged when an endpoint is replaced by its opposite.
Fix the indices and `d`, `f`, `p`, `m`. We observe the label on every pair of distinct indices.
Among stable signed matrices, those labels identify `G` exactly when `p != m` and the labels
determine the opposite pairs (`Recon.Mixed.criterion`).

Under `exchange G`, an entry-preserving involution can swap any two distinct indices.
Under `oddSigns G`, for distinct `i`, `j`, the count `count G i j` is odd exactly when `G i j`
is `1` or `-1`. The E8 counts 27, 1, 12, 0 illustrate this pattern. This file assumes the
pattern when needed and does not prove the E8 table.

Suppose `G` is signed and stable with `exchange G` and `p != m`. For distinct `i`, `j`, `parity`
says that `tally` and `count G i j` have the same parity. Here `tally` counts indices distinct
from both `i` and `j` that carry label `p` towards both. With `oddSigns G` as well, `decode`
says `G i j = 1` iff the label is `p` and `tally` is odd. Under these same assumptions on both
`G` and `H`, `parity_restore` gives equality if the labels agree on every pair of distinct
indices. In particular the opposite pairs then agree.

The characterization `parity_iff` allows both cases. Among signed stable matrices with
`exchange` and `oddSigns`, the off-diagonal labels identify `G` exactly when `p != m`.
If `p = m`, `swap` gives a different matrix in this class with the same off-diagonal labels.

Idea of the argument. A finite set carrying a fixed-point-free involution has even size
(`even_set`). The indices counted by `tally` split into those where `G i k = G j k` and those where
they differ. The second part is carried to itself by the symmetry that interchanges `i` and `j`,
without fixed points, so it is even. In the first part, the indices with `G i k = 1` are exactly
the common contacts counted by `count`, and the rest have `G i k = 0` (the levels `-d` and `-1`
are excluded by uniqueness of opposites and by `p != m`) and pair up under the opposite map
(`zero_even`). Hence `tally` and `count` agree mod 2. With `oddSigns` an odd `tally` leaves only
the levels 1 and -1, and the labels `p`, `m` (with `p != m`) separate those two, which gives
`decode`.
-/
noncomputable section
namespace Recon.Mixed
open Finset
variable {I T : Type*} [Fintype I] {G H : Gram I} {d : ℝ} {f : ℕ → T} {p m : T}

/-- For any distinct `i` and `j`, some permutation `sigma` swaps them, squares to the identity, and
preserves every entry of `G` (`permute G sigma = G`). -/
def exchange (G : Gram I) :=
  ∀ i j, i ≠ j → ∃ σ : Equiv.Perm I, Function.Involutive σ ∧ σ i = j ∧ σ j = i ∧ permute G σ = G

/-- The count of common level-1 indices of distinct `i`, `j` is odd exactly when `G i j` is one of
the two signed levels `1`, `-1`. -/
def oddSigns (G : Gram I) :=
  ∀ i j, i ≠ j → (count G i j % 2 = 1 ↔ G i j = 1 ∨ G i j = -1)

/-- A finite set `S` with a map `r` that is an involution, keeps `S` in `S` and has no fixed point
in `S`, has an even number of elements: it splits into pairs `{k, r k}`. -/
theorem even_set (S : Finset I) (r : I → I) (inv : Function.Involutive r)
    (mem : ∀ k ∈ S, r k ∈ S) (free : ∀ k ∈ S, r k ≠ k) : S.card % 2 = 0 := by
  -- in `Z/2` the sum of `1` over `S` is zero: `sum_involution` cancels each `k` against `r k`, since
  -- `1 + 1 = 0` there, and no element is its own partner
  have e : ∑ _k ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun i _ => r i) (fun _ _ => by decide) (fun i u _ => free i u)
      mem (fun i _ => inv i)
  -- the sum is the size of `S` as an element of `Z/2`, so the size is even
  rw [sum_const,nsmul_eq_mul,mul_one] at e
  simpa only [ZMod.val_natCast,ZMod.val_zero] using congrArg ZMod.val e

/-- In a signed matrix, opposites are unique: if `G i k = -d` and `G j k = -d` then `i = j`. -/
theorem unique_flip (g : Signed G d) (i j k : I) (a : G i k = -d) (b : G j k = -d) :
    i = j := by
  -- `k` is opposite to both `i` and `j`, so the rows of `i` and `j` are both minus the row of `k`;
  -- then `G i j = d`, which forces `i = j` (`diagonal`)
  rw [g.sym] at a b
  apply (diagonal g _ _).mp
  rw [(opposite g k i).mp a,b,neg_neg]

/-- In a signed, stable matrix, the set of indices `k` orthogonal to both `i` and `j` and labelled
`p` towards both has even size. The map `k -> opposite of k` is an involution without fixed points
(`G k k = d` is not `-d`); it keeps orthogonality, and by `Stable.zero` it keeps the labels. -/
theorem zero_even (g : Signed G d) (a : Stable G d f p m) (i j : I)
    (S : Finset I) (hs : ∀ k, k ∈ S ↔ G i k = 0 ∧ G j k = 0 ∧
      label f G i k = p ∧ label f G j k = p) : S.card % 2 = 0 := by
  -- `r k` is an opposite of `k`, with `G (r k) l = - G k l` for all `l`
  choose r hr using g.flip
  -- the entry of `l` with `r k` is minus the entry of `l` with `k`
  have neg (k l : I) : G l (r k) = -G l k := by rw [g.sym,hr,g.sym k]
  -- `r (r k) = k`: `G (r (r k)) k = -(-G k k) = d`, and `d` occurs only on the diagonal (`diagonal`)
  have inv : Function.Involutive r := fun k =>
    (diagonal g _ _).mp (by rw [hr,hr,g.diag,neg_neg])
  -- if `G l k = 0` then the labels at `(l, r k)` and `(l, k)` agree (`Stable.zero`, symmetry of labels)
  have e (l k : I) (z : G l k = 0) : label f G l (r k) = label f G l k := by
    rw [lsym f G l (r k),lsym f G l k]
    exact (a.zero k l (r k) (by rw [g.sym,z]) ((opposite g _ _).mpr (hr k))).symm
  -- `even_set` applies: `r` is an involution, maps `S` to `S`, and has no fixed points in `S`
  apply even_set S r inv
  -- `r k` stays in `S`: it is again orthogonal to `i` and `j`, with the same labels `p`
  · intro k hk
    obtain ⟨u,v,w,x⟩ := (hs k).mp hk
    rw [hs,neg,neg,e i k u,e j k v,u,v,w,x]; simp
  -- no fixed point: `r k = k` would give `G k k = -G k k`, so `d = -d`, contradicting `d > 1`
  · intro k _ eq
    have z := hr k k
    rw [eq,g.diag] at z
    linarith [g.big]

variable [DecidableEq I] [DecidableEq T]
/-- `k` is marked from `i` with label `p`: `k != i` and the label of the pair `(i, k)` is `p`. -/
abbrev marked (G : Gram I) (f : ℕ → T) (p : T) (i k : I) := i ≠ k ∧ label f G i k = p
/-- The number of indices `k` marked with label `p` from both `i` and `j`. -/
def tally (G : Gram I) (f : ℕ → T) (p : T) (i j : I) :=
  (univ.filter fun k => marked G f p i k ∧ marked G f p j k).card

/-- Under `exchange`, with signed stable `G` and `p != m`, for distinct `i`, `j` the number `tally`
of indices marked from both has the same parity as `count G i j`. -/
theorem parity (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m)
    (x : exchange G) (i j : I) (ne : i ≠ j) :
    tally G f p i j % 2 = count G i j % 2 := by
  -- `S` is the set counted by `tally`; split it by whether `G i k = G j k` (`U`) or not (`V`)
  let S := univ.filter fun k => marked G f p i k ∧ marked G f p j k
  let U := S.filter fun k => G i k = G j k
  let V := S.filter fun k => ¬ G i k = G j k
  have total : U.card + V.card = S.card := filter_card_add_filter_neg_card_eq_card _
  -- the symmetry `sigma` interchanging `i` and `j`; it preserves entries, labels and marking
  obtain ⟨σ,inv,si,sj,auto⟩ := x i j ne
  have act (l k : I) : G (σ l) (σ k) = G l k := congrFun (congrFun auto l) k
  have lc (l k : I) : label f G (σ l) (σ k) = label f G l k := by
    rw [label,← perm_count,auto]; rfl
  have mm (l k : I) : marked G f p (σ l) (σ k) ↔ marked G f p l k := by
    simp [marked,lc,σ.injective.eq_iff]
  -- `V` has even size: `sigma` maps `V` to `V` (it swaps the roles of `i` and `j`, so `G i k != G j k`
  -- is kept) and has no fixed point in `V` (a fixed `k` would give `G i k = G j k`)
  have ev : V.card % 2 = 0 := by
    apply even_set V σ inv
    · intro k hk
      simp only [V,S,mem_filter,mem_univ,true_and] at hk ⊢
      have u := mm i k; have v := mm j k
      have s := act i k; have t := act j k
      rw [si] at u s; rw [sj] at v t
      exact ⟨⟨v.mpr hk.1.2,u.mpr hk.1.1⟩,by rw [s,t];exact Ne.symm hk.2⟩
    · intro k hk fixed
      have z := act i k
      rw [si,fixed] at z
      exact (mem_filter.mp hk).2 z.symm
  -- the indices of `U` at level 1 from `i` are exactly the common contacts of `i` and `j`: a contact
  -- is `!= i`, `!= j` (the entry would be `d`), and has label `p` by `Stable.pos`
  have eq : (U.filter fun k => G i k = 1) =
      univ.filter fun k => G i k = 1 ∧ G j k = 1 := by
    ext k
    simp only [U,S,mem_filter,mem_univ,true_and,marked]
    constructor
    · rintro ⟨⟨_,u⟩,v⟩; exact ⟨v,u.symm.trans v⟩
    rintro ⟨u,v⟩
    have b := g.big
    exact ⟨⟨⟨⟨by intro h; rw [h,g.diag] at u;linarith,a.pos i k u⟩,
      ⟨by intro h; rw [h,g.diag] at v;linarith,a.pos j k v⟩⟩,u.trans v.symm⟩,u⟩
  -- the rest of `U` is orthogonal to `i` and `j`: level `-d` would make `i = j` (`unique_flip`), level
  -- `-1` would give label `m = p`, level 1 is excluded; so `zero_even` shows this part is even
  have ez : (U.filter fun k => ¬ G i k = 1).card % 2 = 0 := by
    apply zero_even g a i j
    intro k
    simp only [U,S,mem_filter,mem_univ,true_and,marked]
    constructor
    · rintro ⟨⟨⟨⟨ik,l⟩,⟨_,r⟩⟩,t⟩,nn⟩
      have zero : G i k = 0 := by
        rcases g.levels i k ik with e|e|e|e
        · exact (ne (unique_flip g i j k e (t.symm.trans e))).elim
        · exact (sep (l.symm.trans (a.neg i k e))).elim
        · exact e
        exact (nn e).elim
      exact ⟨zero,t.symm.trans zero,l,r⟩
    rintro ⟨u,v,l,r⟩
    have b := g.big
    exact ⟨⟨⟨⟨by intro h; rw [h,g.diag] at u;linarith,l⟩,
      ⟨by intro h; rw [h,g.diag] at v;linarith,r⟩⟩,u.trans v.symm⟩,by rw [u];norm_num⟩
  -- `S` is the disjoint union of `V`, the level-1 part and the rest of `U`; the sizes are even,
  -- `count` and even, so `omega` gives `S` and `count` the same parity
  have split := filter_card_add_filter_neg_card_eq_card (s := U) (fun k => G i k = 1)
  rw [eq] at split
  change S.card % 2 = _
  unfold count
  omega


/-- For signed, stable `G` with `exchange` and `oddSigns` and `p != m`, a pair of distinct indices is
at level 1 exactly when its label is `p` and `tally` is odd. An odd `tally` leaves levels `1` and
`-1`, and the distinct labels `p`, `m` separate them. -/
theorem decode (g : Signed G d) (a : Stable G d f p m) (sep : p ≠ m)
    (x : exchange G) (o : oddSigns G) (i j : I) (ne : i ≠ j) :
    G i j = 1 ↔ label f G i j = p ∧ tally G f p i j % 2 = 1 := by
  rw [parity g a sep x i j ne,o i j ne]
  constructor
  · exact fun t => ⟨a.pos i j t,Or.inl t⟩
  rintro ⟨l,e|e⟩
  · exact e
  exact (sep (l.symm.trans (a.neg i j e))).elim

/-- Fix `d`, `f`, `p`, `m` with `p != m`. Suppose both matrices are signed and stable and both
satisfy `exchange` and `oddSigns`. If their labels agree on every pair of distinct indices,
then the matrices are equal. The labels determine `tally`, so `decode` gives the same
level-1 pairs and `restore` gives equality. -/
theorem parity_restore (g : Signed G d) (h : Signed H d) (a : Stable G d f p m)
    (b : Stable H d f p m) (sep : p ≠ m) (x : exchange G) (y : exchange H)
    (o : oddSigns G) (u : oddSigns H) (eq : same f G H) : G = H := by
  -- the marked pairs agree, since the labels agree off the diagonal
  have t (i j : I) : marked G f p i j ↔ marked H f p i j := by
    by_cases ne : i = j
    · simp [marked,ne]
    simp only [marked,eq i j ne]
  -- so the counts `tally` agree
  have c (i j : I) : tally G f p i j = tally H f p i j := by
    unfold tally
    congr 1
    ext k
    simp only [mem_filter,t]
  -- `restore` with the readout "level is 1" (it separates `1` from `-1`); both matrices read
  -- level 1 by `decode`
  apply restore g h (fun r => r = 1) (by norm_num)
  intro i j ne
  apply propext
  dsimp only
  rw [decode g a sep x o i j ne,decode h b sep y u i j ne,eq i j ne,c]

/-- Among signed stable matrices with `exchange` and `oddSigns`, the off-diagonal labels
identify `G` exactly when `p != m`. If `p = m`, `swap` gives a different matrix with the same
off-diagonal labels. Renaming preserves signedness, stability, `exchange` and `oddSigns`.
If `p != m`, apply `parity_restore`. -/
theorem parity_iff (g : Signed G d) (a : Stable G d f p m)
    (x : exchange G) (o : oddSigns G) :
    (∀ H, Signed H d → Stable H d f p m → exchange H → oddSigns H →
      same f G H → G = H) ↔ p ≠ m := by
  constructor
  · intro ok loss
    -- if `p = m`, take the swap permutation `sigma` of `Recon.Mixed.swap`
    obtain ⟨σ,s,bad⟩ := swap g a loss
    apply bad
    -- the permuted matrix is signed and stable; it remains to show it has `exchange` and `oddSigns`
    apply ok _ (relabel g σ) (perm_stable a σ) _ _ s
    -- `exchange`: transport the symmetry `tau` of the pair `(sigma i, sigma j)` back: first `sigma`,
-- then `tau`, then `sigma.symm`; it swaps `i` and `j` and still squares to the identity
    · intro i j ne
      obtain ⟨τ,inv,r,l,e⟩ := x (σ i) (σ j) (σ.injective.ne ne)
      refine ⟨(σ.trans τ).trans σ.symm,fun k => ?_,by simp [r],by simp [l],?_⟩
      · simp [inv _]
      · funext i j
        simpa [permute] using congrFun (congrFun e (σ i)) (σ j)
    · intro i j ne
      rw [perm_count]
      exact o _ _ (σ.injective.ne ne)
  exact fun sep H h b y u eq => parity_restore g h a b sep x y o u eq

end Recon.Mixed
