import Synergetics.VacancyHistory

/-!
# Vertex-deleted subgraphs

A card is the induced graph left after removing one vertex. Two cards
are isomorphic when there is a bijection of surviving sites preserving
and reflecting adjacency. The map has no condition at the missing site.

For every positive scale, card isomorphism is equivalent to belonging
to the same automorphism orbit in the intact FCC crystal.

Deleting one site leaves a graph called its card. In an arbitrary
graph two isomorphic cards need not come from the same orbit.
See [FuhlbruckEtAl2024], Figure 1(a) and Section 2.2, for the
Harary-Palmer tree and the relation to rooted walk counts.

In a fixed positive-scale crystal `cards_iff_orbit` rules out
this ambiguity. An isomorphism preserves surviving totals.
The finite deletion test then gives a symmetry of the intact
graph. Conversely such a symmetry restricts to the cards.
Thus `cards_iff_totals` tests card isomorphism using counts only
through the site threshold. It doesn't reconstruct an unknown
parent graph from its cards.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false

namespace Synergetics.Vacancy

open Finset

namespace Graph

variable {α : Type} [DecidableEq α] (G : Graph α)

/-- Isomorphism of the two vertex-deleted induced subgraphs. Only
values of f on the first surviving set matter. -/
def CardsIso (a b : α) : Prop :=
  ∃ f : α → α, Set.BijOn f ↑(G.sites.erase a) ↑(G.sites.erase b) ∧
    ∀ x ∈ G.sites.erase a, ∀ y ∈ G.sites.erase a,
      (y ∈ G.adj x ↔ f y ∈ G.adj (f x))

/-- A walk starting at the removed site cannot avoid it, even at length zero. -/
private theorem avoid_self (a : α) (n : Nat) : G.avoid a n a = 0 := by
  cases n <;> simp [avoid]

/-- Isomorphic cards have identical walk totals at every round. -/
theorem card_totals {a b : α} (h : G.CardsIso a b) (n : Nat) :
    G.remaining a n = G.remaining b n := by
  obtain ⟨f,⟨maps,inj,surj⟩,edges⟩ := h
  -- Compare avoiding walks first at corresponding surviving starting sites.
  have localEq (t : Nat) (x : α) (hx : x ∈ G.sites.erase a) :
      G.avoid a t x = G.avoid b t (f x) := by
    induction t generalizing x with
    | zero =>
      simp only [avoid,if_neg (mem_erase.mp hx).1,if_neg (mem_erase.mp (maps hx)).1]
    | succ t ih =>
      rw [avoid,avoid,if_neg (mem_erase.mp hx).1,if_neg (mem_erase.mp (maps hx)).1,
        ← sum_erase (G.adj x) (G.avoid_self a t),
        ← sum_erase (G.adj (f x)) (G.avoid_self b t)]
      have live (y : α) (hy : y ∈ (G.adj x).erase a) : y ∈ G.sites.erase a :=
        mem_erase.mpr ⟨(mem_erase.mp hy).1,G.closed (mem_erase.mp hx).2 (mem_erase.mp hy).2⟩
      refine sum_bij (fun y _ => f y) ?_ ?_ ?_ ?_
      · intro y hy
        exact mem_erase.mpr ⟨(mem_erase.mp (maps (live y hy))).1,
          (edges x hx y (live y hy)).mp (mem_erase.mp hy).2⟩
      · intro y hy z hz e
        exact inj (live y hy) (live z hz) e
      · intro z hz
        have mem : z ∈ G.sites.erase b := mem_erase.mpr
          ⟨(mem_erase.mp hz).1,G.closed (mem_erase.mp (maps hx)).2 (mem_erase.mp hz).2⟩
        obtain ⟨y,hy,rfl⟩ := surj mem
        exact ⟨y,mem_erase.mpr ⟨(mem_erase.mp hy).1,
          (edges x hx y hy).mpr (mem_erase.mp hz).2⟩,rfl⟩
      · intro y hy
        exact ih _ (live y hy)
  unfold remaining
  -- Sum the local equalities over the bijection of surviving sites.
  rw [← sum_erase G.sites (G.avoid_self a n),← sum_erase G.sites (G.avoid_self b n)]
  refine sum_bij (fun x _ => f x) (fun _ hx => maps hx)
    (fun _ hx _ hy e => inj hx hy e) ?_ (localEq n)
  intro y hy
  obtain ⟨x,hx,e⟩ := surj hy
  exact ⟨x,hx,e⟩

end Graph

open Synergetics.FCC

variable {m : Nat} {p q : FCC.Point}

/-- Restrict an automorphism of the full graph to the surviving sites. -/
theorem cards_of_orbit (hp : Inside m p)
    (h : SameOrbit m p q) : (crystal m).CardsIso p q := by
  obtain ⟨f,g,hf,hg,fp,_⟩ := h
  -- The inverse action gives injectivity before restricting to the surviving sites.
  have inj {x y : FCC.Point} (hx : Inside m x) (hy : Inside m y) (e : f x = f y) : x = y :=
    (hf _ hx).2.1.symm.trans ((congrArg g e).trans (hf _ hy).2.1)
  have live {x : FCC.Point} (hx : x ∈ (crystal m).sites.erase p) : Inside m x :=
    (mem_crystal m x).mp (mem_erase.mp hx).2
  -- Check the restriction on vertices in both directions and then on their edges.
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    refine mem_erase.mpr ⟨?_,(mem_crystal m _).mpr (hf _ (live hx)).1⟩
    intro e
    exact (mem_erase.mp (Finset.mem_coe.mp hx)).1 (inj (live hx) hp (e.trans fp.symm))
  · intro x hx y hy eq
    exact inj (live hx) (live hy) eq
  · intro y hy
    have hi := (mem_crystal m _).mp (mem_erase.mp hy).2
    have e := (hg _ hi).2.1
    refine ⟨g y,mem_erase.mpr ⟨?_,(mem_crystal m _).mpr (hg _ hi).1⟩,e⟩
    intro en
    exact (mem_erase.mp (Finset.mem_coe.mp hy)).1 (e.symm.trans ((congrArg f en).trans fp))
  · intro x hx y hy
    change y ∈ (neighbors m x).toFinset ↔ f y ∈ (neighbors m (f x)).toFinset
    rw [List.mem_toFinset,List.mem_toFinset,← (hf _ (live hx)).2.2.mem_iff]
    constructor
    · exact List.mem_map_of_mem
    · intro hmem
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hmem
      have hz' : Inside m z := of_decide_eq_true (List.mem_filter.mp hz).2
      exact (inj hz' (live hy) eq) ▸ hz

/-- There are no pseudosimilar vertices in any of these crystals.
Isomorphism of the two cards forces equivalence in the full graph. -/
theorem cards_iff_orbit (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (crystal m).CardsIso p q ↔ SameOrbit m p q :=
  ⟨fun h => (deletion_iff_orbit hm hp hq).mp
      (fun t _ => (crystal m).card_totals h t),
    cards_of_orbit hp⟩

/-- Within a positive-scale crystal, two cards are isomorphic exactly when the deleted sites have equal
keys. -/
theorem cards_iff_key (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (crystal m).CardsIso p q ↔ key p = key q :=
  (cards_iff_orbit hm hp hq).trans (orbit_iff_key_all hm hp hq)

/-- A finite, purely graph-based isomorphism test for this family of cards. -/
theorem cards_iff_totals (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (crystal m).CardsIso p q ↔
      ∀ t ≤ depth m, deleted m p t = deleted m q t :=
  (cards_iff_orbit hm hp hq).trans (deletion_iff_orbit hm hp hq).symm

end Synergetics.Vacancy
