import Recon.Counts

/-!
References. `Root X` models the roots e_a - e_b (a /= b) of the root system of
type A, and `gram` is their inner product (`realization`).

What this file supplies. An element of `Root X` is an ordered pair `(a, b)` of distinct elements of
a type `X` with `n` elements, standing for the vector `e_a - e_b` (`vector`). `gram` is the inner
product of two such vectors (`realization`); it is 2 on equal roots, -2 between a root and its
reverse `rev`, and 1, 0 or -1 on all other pairs of distinct roots. The file proves the counting
facts that `Recon.Family` needs: a root has `2*(n-2)` neighbours at inner product 1 (`degree`), two
distinct roots with the same first entry have `n-3` common neighbours (`same_first`), reversing both
roots keeps the count (`reverse_count`), and two roots with different first entries and different
second entries have 0, 1 or 2 common neighbours, according to two coincidences (`cross`).

Idea of the argument. The neighbours of the root `(a, b)` are the roots `(a, x)` and `(x, b)` with
`x` outside `{a, b}`. Roots with a fixed first entry `a` and second entry in a set `s` not
containing `a` correspond to the elements of `s` (`line`), and reversing roots exchanges the
two kinds (`reverse_card`). All other counts are finite counting of such sets.

Route compared with the literature. The roots here are the standard vectors `e_a - e_b` of type A;
[Humphreys1990] is a background reference on finite reflection groups (catalogue entry only:
Chapters 1 and 2 are "Finite reflection groups" and "Classification of finite reflection groups";
the book text was not read). The graph on roots whose edges are the pairs with inner product 1 is
regular of degree `2(h - 2)` for an irreducible simply laced root system with Coxeter number `h`
([BrowneOCathain2026], Proposition 3.8; adjacent there means the difference is a root, which for
roots of squared length 2 is inner product 1); type A on `n` letters has `h = n`, which agrees with
`degree`. We checked the statement and did not compare its proof. We did not find the
common-neighbour counts `same_first` and `cross` stated in the sources consulted; they are proved
here by direct counting, and we read no published proof to compare with.

References.
[Humphreys1990] J. E. Humphreys, "Reflection Groups and Coxeter Groups", Cambridge University
Press, 1990, doi:10.1017/CBO9780511623646.
[BrowneOCathain2026] P. J. Browne and P. O Cathain, "Cliques in graphs constructed from Strongly
Orthogonal Subsets in exceptional root systems", arXiv:2604.02983, 2026.
-/
noncomputable section
namespace Recon.A
open Finset
variable {X : Type*} [DecidableEq X]
/-- An ordered pair `(a, b)` of distinct elements of `X`, standing for the root `e_a - e_b` of
type A. -/
@[ext] structure Root (X : Type*) where
  a : X
  b : X
  ne : a ≠ b
  deriving DecidableEq

/-- The reversed root `(b, a)`, standing for `e_b - e_a = - (e_a - e_b)`. -/
def rev (i : Root X) : Root X := ⟨i.b,i.a,i.ne.symm⟩
/-- The inner product of the vectors of two roots, written as indicators of coincidences between
entries: `[a = a'] + [b = b'] - [a = b'] - [b = a']`. -/
def gram (i j : Root X) : ℝ :=
  (if i.a = j.a then 1 else 0) + (if i.b = j.b then 1 else 0) -
  (if i.a = j.b then 1 else 0) - (if i.b = j.a then 1 else 0)
/-- The vector `e_a - e_b` of a root, as a function `X -> R`. -/
def vector (i : Root X) (x : X) : ℝ :=
  (if i.a = x then 1 else 0) - (if i.b = x then 1 else 0)

/-- Every root has inner product 2 with itself (its entries `a`, `b` are distinct). -/
theorem diag (i : Root X) : gram i i = 2 := by
  norm_num [gram,i.ne,i.ne.symm]
/-- The inner product is symmetric. -/
theorem sym (i j : Root X) : gram i j = gram j i := by
  unfold gram
  simp only [eq_comm (a := i.a),eq_comm (a := i.b)]
  ring
/-- The reverse of a root has the negative inner product with every root. -/
theorem flip (i j : Root X) : gram (rev i) j = -gram i j := by
  simp only [gram,rev]
  ring
/-- Two roots have inner product 1 exactly when they share their first entry but not their second,
or share their second but not their first. -/
theorem pos (i j : Root X) :
    gram i j = 1 ↔ (i.a = j.a ∧ i.b ≠ j.b) ∨ (i.b = j.b ∧ i.a ≠ j.a) := by
  have h := i.ne
  have k := j.ne
  -- split on the equality tests in `gram`. If exactly one same-position equality holds, the distinct
  -- entries of each root rule out both cross equalities and the value is 1; if both hold the value
  -- is 2; if neither holds only subtraction terms remain, so the value is at most 0
  unfold gram
  split_ifs <;> first | contradiction | norm_num <;> grind

variable [Fintype X]
-- `Root X` is the type of pairs `(a, b)` with `a != b`, which is finite
instance : Fintype (Root X) := Fintype.ofEquiv {x : X × X // x.1 ≠ x.2}
  ⟨fun x => ⟨x.val.1,x.val.2,x.property⟩,fun x => ⟨(x.a,x.b),x.ne⟩,fun _ => rfl,fun _ => rfl⟩

/-- The roots are realised by the vectors `e_a - e_b`: the dot product of `vector i` and
`vector j` is `gram i j`. -/
theorem realization (i j : Root X) : vector i ⬝ᵥ vector j = gram i j := by
  -- expand the dot product coordinatewise; summing the indicator terms over `x` leaves the four
  -- coincidences of `gram`, and `ring` reorders them
  simp only [dotProduct,vector,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    mem_univ,ite_true,gram]
  simp only [eq_comm (a := j.a),eq_comm (a := j.b)]
  ring

/-- For `a` outside `s`, the roots with first entry `a` and second entry in `s` are as many as the
elements of `s`: send a root to its second entry. -/
theorem line (a : X) (s : Finset X) (miss : a ∉ s) :
    (univ.filter fun k : Root X => a = k.a ∧ k.b ∈ s).card = s.card := by
  apply card_bij (fun k _ => k.b)
  · intro k h; exact (mem_filter.mp h).2.2
  · intro k u l v e
    exact Root.ext ((mem_filter.mp u).2.1.symm.trans (mem_filter.mp v).2.1) e
  · intro b hb
    have ne : a ≠ b := fun h => miss (h.symm ▸ hb)
    exact ⟨⟨a,b,ne⟩,mem_filter.mpr ⟨mem_univ _,rfl,hb⟩,rfl⟩

/-- Reversing roots is a bijection, so a property of the reverse root is shared by as many roots as
the property itself. -/
theorem reverse_card (p : Root X → Prop) [DecidablePred p] :
    (univ.filter fun k => p (rev k)).card = (univ.filter p).card := by
  apply card_bij (fun k _ => rev k)
  · intro k h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro i _ j _ e; exact congrArg rev e
  · intro k h; exact ⟨rev k,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩

/-- A root has `2*(n-2)` neighbours at inner product 1 (`n = card X`). They are the roots `(a, x)`
and the roots `(x, b)` with `x` outside `{a, b}`, which are `n-2` of each kind and cannot
coincide. -/
theorem degree (i : Root X) : (rows gram i).card = 2*(Fintype.card X-2) := by
  -- `s` is `X` without `a` and `b`, so it has `n-2` elements
  let s := (univ.erase i.a).erase i.b
  have sz : s.card = Fintype.card X - 2 := by
    simp [s,card_erase_eq_ite,i.ne.symm]; omega
  -- roots `(a, x)` with `x` in `s`, and roots `(x, b)` with `x` in `s` (the second after reversing
  -- roots, `reverse_card`): `n-2` of each kind
  have h := line i.a s (by simp [s])
  have l := line i.b s (by simp [s])
  rw [← reverse_card] at l
  -- the two kinds `u` and `v` have no root in common: a common root would have second entry `b` in `s`
  let u := univ.filter fun k : Root X => i.a = k.a ∧ k.b ∈ s
  let v := univ.filter fun k : Root X => i.b = k.b ∧ k.a ∈ s
  have dis : Disjoint u v := by
    rw [disjoint_left]
    intro k a b
    have c := (mem_filter.mp a).2.2
    rw [← (mem_filter.mp b).2.1] at c
    simp [s] at c
  -- by `pos`, the neighbours of `i` are exactly the union of the two kinds
  have eq : rows gram i = u ∪ v := by
    ext k
    have a := k.ne
    simp [rows,pos,u,v,s]
    <;> grind
  rw [eq,card_union_of_disjoint dis, two_mul]
  exact congrArg₂ (· + ·) (h.trans sz) (l.trans sz)

/-- Two roots `(a, b)` and `(a, c)` with the same first entry and `b != c` have `n-3` common
neighbours at inner product 1: the roots `(a, x)` with `x` outside `{a, b, c}`. A neighbour
`(x, b)` of `(a, b)` has `x != a`; its inner product with `(a, c)` is then `-[c = x]`, so it is
not a common neighbour. -/
theorem same_first (i j : Root X) (a : i.a = j.a) (b : i.b ≠ j.b) :
    count gram i j = Fintype.card X - 3 := by
  -- `s` is `X` without `a`, `b`, `c`: `n-3` elements (`a`, `b`, `c` are distinct)
  let s := ((univ.erase i.a).erase i.b).erase j.b
  have z : j.b ≠ i.a := a.symm ▸ j.ne.symm
  have sz : s.card = Fintype.card X - 3 := by
    simp [s,card_erase_eq_ite,i.ne.symm,z,b.symm]; omega
  -- the common neighbours are the roots `(a, x)` with `x` in `s`, counted by `line`
  refine Eq.trans ?_ ((line i.a s (by simp [s])).trans sz)
  unfold count
  congr 1
  ext k
  have e := k.ne
  simp [pos,s]
  <;> grind

/-- Reversing both roots does not change the number of common neighbours: send each common neighbour
`k` to `rev k`; reversing both arguments of the inner product changes its sign twice, so it is
unchanged, and reversing is a bijection of the roots (`reverse_card`). -/
theorem reverse_count (i j : Root X) : count gram (rev i) (rev j) = count gram i j := by
  unfold count
  -- the inner product of two reversed roots is unchanged (`flip` twice, then `neg_neg`)
  rw [← reverse_card (fun k => gram (rev i) k = 1 ∧ gram (rev j) k = 1)]
  have e (x y : Root X) : gram (rev x) (rev y) = gram x y := by
    rw [flip,sym x,flip,sym y,neg_neg]
  simp only [e]

/-- The set holding the single root `(a, b)` when `a != b`, and the empty set when `a = b`. -/
def slot (a b : X) : Finset (Root X) := if h : a ≠ b then {⟨a,b,h⟩} else ∅
/-- A root lies in `slot a b` exactly when its entries are `a` and `b`. -/
theorem slot_mem (i : Root X) (a b : X) : i ∈ slot a b ↔ i.a = a ∧ i.b = b := by
  have z := i.ne
  unfold slot
  split
  · simp [Root.ext_iff]
  · simp; grind

/-- Take roots `(a, b)` and `(c, d)` with `a != c` and `b != d`. A neighbour of the first is `(a, x)`
or `(x, b)`, of the second `(c, y)` or `(y, d)`, and `a != c`, `b != d` rule out all pairings except
`(a, d)` and `(c, b)`. Each is a root only if its two entries differ, so the count is
`[a != d] + [c != b]` (each bracket is 1 if the condition holds, 0 otherwise). -/
theorem cross (i j : Root X) (a : i.a ≠ j.a) (b : i.b ≠ j.b) :
    count gram i j = (if i.a = j.b then 0 else 1) + (if j.a = i.b then 0 else 1) := by
  -- the two candidate roots are different, since `a != c`
  have dis : Disjoint (slot i.a j.b) (slot j.a i.b) := by
    simp only [disjoint_left,slot_mem]
    grind
  -- the common neighbours are exactly the two candidate roots (`pos`)
  have eq : (univ.filter fun k => gram i k = 1 ∧ gram j k = 1) = slot i.a j.b ∪ slot j.a i.b := by
    ext k; simp only [mem_filter,mem_univ,true_and,pos,mem_union,slot_mem]; grind
  -- each `slot` has one element when its entries differ and none when they coincide
  rw [count,eq,card_union_of_disjoint dis]
  have sc (u v : X) : (slot u v).card = if u = v then 0 else 1 := by
    by_cases e : u = v <;> simp [slot,e]
  rw [sc,sc]

end Recon.A
