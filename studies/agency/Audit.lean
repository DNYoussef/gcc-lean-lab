import Revision
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

set_option autoImplicit false
noncomputable section

namespace Audit
open Finset Revision

variable {P X : Type} [DecidableEq X]

-- A single bit per test, from the full roster in a declared outage.
def serves (menu : P -> Finset X) (down : Finset X) : Prop :=
  exists f : P -> X, Function.Injective f /\
    forall p, Membership.mem (menu p \ down) (f p)

-- The prior certificate uses the group bound in Revision.sharedReserve.
def prior (menu : P -> Finset X) (g b : Nat) : Prop :=
  forall team : Finset P, team.Nonempty -> team.card <= g ->
    team.card + b <= (team.biUnion menu).card

def hits (tests : Finset (Finset X)) (g b : Nat) : Prop :=
  forall pool : Finset X, pool.card = g+b ->
    exists d, Membership.mem tests d /\ HasSubset.Subset d pool /\ d.card = b

-- This test family detects every remaining fault under the certificate.
def complete (P : Type) (tests : Finset (Finset X)) (g b : Nat) : Prop :=
  forall menu : P -> Finset X, prior menu g b ->
    (forall d, Membership.mem tests d -> serves menu d) -> reassign menu b

variable [Fintype P]

theorem criterion (menu : P -> Finset X) (d : Finset X) :
    serves menu d <->
    forall team : Finset P, team.card <= ((team.biUnion menu) \ d).card := by
  rw [show serves menu d =
    (exists f : P -> X, Function.Injective f /\
      forall p, Membership.mem (menu p \ d) (f p)) from rfl,
      <- all_card_le_biUnion_card_iff_existsInjective' (fun p => menu p \ d)]
  have eq (t : Finset P) :
      t.biUnion (fun p => menu p \ d) = (t.biUnion menu) \ d := by
    ext x
    simp only [mem_sdiff, mem_biUnion]
    constructor
    . intro ex
      cases ex; rename_i p hp
      exact And.intro (Exists.intro p (And.intro hp.1 hp.2.1)) hp.2.2
    . intro both
      cases both.1; rename_i p hp
      exact Exists.intro p (And.intro hp.1 (And.intro hp.2 both.2))
  simp_rw [eq]

variable [Fintype X] [DecidableEq P]

-- Restrict exactly g+1 people to a fixed pool of g+b seats.
def narrow (team : Finset P) (pool : Finset X) (p : P) : Finset X :=
  if Membership.mem team p then pool else univ

omit [Fintype P] in
theorem menus (t team : Finset P) (pool : Finset X) (active : t.Nonempty) :
    t.biUnion (narrow team pool) =
      if HasSubset.Subset t team then pool else univ := by
  classical
  split
  . rename_i sub
    ext x
    rw [mem_biUnion]
    constructor
    . intro ex
      cases ex; rename_i p hp
      simpa [narrow,sub hp.1] using hp.2
    . intro hx
      cases active; rename_i p hp
      exact Exists.intro p (And.intro hp (by simpa [narrow,sub hp] using hx))
  . rename_i bad
    cases not_subset.mp bad; rename_i p hp
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr (Exists.intro p (And.intro hp.1 (by simp [narrow,hp.2])))

omit [Fintype P] in
theorem narrowPrior (team : Finset P) (pool : Finset X) (g b : Nat)
    (size : pool.card = g+b) : prior (narrow team pool) g b := by
  intro t active small
  rw [menus t team pool active]
  split
  . omega
  . exact (Nat.add_le_add_right small b).trans (size.ge.trans (card_le_card (subset_univ _)))

theorem detects (team : Finset P) (pool d : Finset X) (g b : Nat)
    (mass : Fintype.card P + b <= Fintype.card X)
    (many : team.card = g+1) (size : pool.card = g+b) (small : d.card <= b) :
    Not (serves (narrow team pool) d) <->
      HasSubset.Subset d pool /\ d.card = b := by
  constructor
  . intro fail
    by_contra miss
    apply fail
    rw [criterion]
    intro t
    by_cases active : t.Nonempty
    . rw [menus t team pool active]
      split
      . rename_i sub
        have lo := card_le_card sub
        have H := card_sdiff_add_card_inter pool d
        have J : (Inter.inter pool d).card <= d.card := card_le_card inter_subset_right
        by_contra bad
        have eq : (Inter.inter pool d).card = d.card := by omega
        have de : Inter.inter pool d = d := eq_of_subset_of_card_le inter_subset_right eq.ge
        apply miss
        have ds : HasSubset.Subset d pool := by
          conv => lhs; rw [<- de]
          exact inter_subset_left
        exact And.intro ds (by omega)
      . have enough := card_le_univ t
        have lo := le_card_sdiff d (univ : Finset X)
        rw [card_univ] at lo
        omega
    . simp [not_nonempty_iff_eq_empty.mp active]
  . intro lost pass
    have h := (criterion _ _).mp pass team
    have act : team.Nonempty := card_pos.mp (by omega)
    rw [menus team team pool act, if_pos (Subset.refl _),
        card_sdiff_of_subset lost.1, lost.2] at h
    omega

-- Tests may repeat. Count tickets rather than distinct outages.
variable {M : Type} [Fintype M]

def hitsOn (test : M -> Finset X) (b : Nat) (pool : Finset X) : Finset M := by
  classical
  exact univ.filter (fun j => HasSubset.Subset (test j) pool /\ (test j).card = b)

def detectsOn (test : M -> Finset X) (menu : P -> Finset X) : Finset M := by
  classical
  exact univ.filter (fun j => Not (serves menu (test j)))

theorem tickets (test : M -> Finset X) (g b d : Nat)
    (pos : 0 < g) (more : g < Fintype.card P)
    (mass : Fintype.card P + b <= Fintype.card X)
    (valid : forall j, (test j).card <= b) :
    (forall menu : P -> Finset X, prior menu g b -> Not (reassign menu b) ->
      d <= (detectsOn test menu).card) <->
    forall pool : Finset X, pool.card = g+b -> d <= (hitsOn test b pool).card := by
  classical
  constructor
  . intro ok pool size
    have bound : g+1 <= (univ : Finset P).card := by simpa using more
    cases exists_subset_card_eq bound; rename_i team ht
    have bad : Not (reassign (narrow team pool) b) := by
      intro h
      have act : team.Nonempty := card_pos.mp (by omega)
      have low := (sharedReserve _ _).mp h team act
      rw [menus team team pool act, if_pos (Subset.refl _)] at low
      omega
    apply (ok _ (narrowPrior team pool g b size) bad).trans
    apply card_le_card
    intro j h
    exact mem_filter.mpr (And.intro (mem_univ j)
      ((detects team pool (test j) g b mass ht.2 size (valid j)).mp (mem_filter.mp h).2))
  . intro cover menu ok fail
    rw [sharedReserve] at fail
    push_neg at fail
    cases fail; rename_i t ht
    have large : g < t.card := by
      by_contra small
      exact (not_lt_of_ge (ok t ht.1 (le_of_not_gt small))) ht.2
    have many : g+b <= (t.biUnion menu).card := by
      cases exists_subset_card_eq large.le; rename_i r hr
      have bound := ok r (card_pos.mp (by rw [hr.2]; exact pos)) hr.2.le
      rw [hr.2] at bound
      exact bound.trans (card_le_card (biUnion_subset_biUnion_of_subset_left menu hr.1))
    cases exists_subset_card_eq many; rename_i pool hp
    apply (cover pool hp.2).trans
    apply card_le_card
    intro j hit
    have q : HasSubset.Subset (test j) pool /\ (test j).card = b := (mem_filter.mp hit).2
    refine mem_filter.mpr (And.intro (mem_univ j) ?_)
    intro pass
    have lo := (criterion menu (test j)).mp pass t
    rw [card_sdiff_of_subset (Subset.trans q.1 hp.1), q.2] at lo
    omega

theorem exactTests (tests : Finset (Finset X)) (g b : Nat)
    (pos : 0 < g) (more : g < Fintype.card P)
    (mass : Fintype.card P + b <= Fintype.card X)
    (valid : forall d, Membership.mem tests d -> d.card <= b) :
    complete P tests g b <-> hits tests g b := by
  classical
  let test := fun j : tests => j.val
  have eq := tickets test g b 1 pos more mass (fun j => valid j j.property)
  constructor
  . intro works pool size
    have hit (menu : P -> Finset X) (ok : prior menu g b)
        (fail : Not (reassign menu b)) : 1 <= (detectsOn test menu).card := by
      apply card_pos.mpr
      by_contra missing
      apply fail
      apply works menu ok
      intro d hd
      by_contra bad
      exact missing (Exists.intro (Subtype.mk d hd)
        (mem_filter.mpr (And.intro (mem_univ _) bad)))
    cases card_pos.mp (eq.mp hit pool size); rename_i j hj
    exact Exists.intro j.val (And.intro j.property (mem_filter.mp hj).2)
  . intro cov menu ok pass
    have hit (pool : Finset X) (size : pool.card = g+b) :
        1 <= (hitsOn test b pool).card := by
      cases cov pool size; rename_i d hd
      exact card_pos.mpr (Exists.intro (Subtype.mk d hd.1)
        (mem_filter.mpr (And.intro (mem_univ _) hd.2)))
    by_contra fail
    cases card_pos.mp (eq.mpr hit menu ok fail); rename_i j hj
    exact (mem_filter.mp hj).2 (pass j.val j.property)


open SimpleGraph

-- For a budget of two, draw the untested pairs as edges.
def missed (t : Finset (Finset X)) : SimpleGraph X where
  Adj u v := Ne u v /\ Not (Membership.mem t ({u,v} : Finset X))
  symm := by
    intro x y h
    rw [pair_comm]
    exact And.intro h.1.symm h.2

instance (t : Finset (Finset X)) : DecidableRel (missed t).Adj :=
  fun i j => inferInstanceAs (Decidable (Ne i j /\ Not (Membership.mem t ({i,j} : Finset X))))

omit [Fintype X] in
theorem pairs (t : Finset (Finset X)) (g : Nat) :
    hits t g 2 <-> (missed t).CliqueFree (g + 2) := by
  constructor
  . intro ok s bad
    cases ok s bad.card_eq; rename_i d h
    have td := h.1
    have sub := h.2.1
    have size := h.2.2
    cases card_eq_two.mp size; rename_i x hx
    cases hx; rename_i y hy
    have xy := hy.1
    have eq := hy.2
    subst d
    exact (bad.isClique (show Membership.mem s x from sub (by simp))
      (show Membership.mem s y from sub (by simp)) xy).2 td
  . intro free s size
    by_contra no
    apply free s
    refine { card_eq := size, isClique := ?_ }
    intro x hx y hy xy
    apply And.intro xy
    intro td
    apply no
    refine Exists.intro {x,y} (And.intro td (And.intro ?_ (card_eq_two.mpr
      (Exists.intro x (Exists.intro y (And.intro xy rfl))))))
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    . exact hx
    . exact hy

-- The tests complementary to a graph.
def outside (G : SimpleGraph X) [DecidableRel G.Adj] :=
  univ.powersetCard 2 \ G.edgeFinset.image Sym2.toFinset

omit [Fintype X] in
theorem twoInjective : Function.Injective (@Sym2.toFinset X _) := by
  intro x y eq
  apply Sym2.ext
  intro z
  rw [<- Sym2.mem_toFinset, <- Sym2.mem_toFinset, eq]

theorem recover (G : SimpleGraph X) [DecidableRel G.Adj] :
    missed (outside G) = G := by
  ext x y
  change (Ne x y /\ Not (Membership.mem (outside G) {x,y})) <-> _
  have exactly : Membership.mem (G.edgeFinset.image Sym2.toFinset) {x,y} <-> G.Adj x y := by
    rw [<- Sym2.toFinset_mk_eq, mem_image]
    constructor
    . intro h
      cases h; rename_i e he
      have eq := twoInjective he.2
      subst e
      exact G.mem_edgeSet.mp (mem_edgeFinset.mp he.1)
    . intro h
      exact Exists.intro (Sym2.mk (x,y))
        (And.intro (mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)) rfl)
  rw [outside, mem_sdiff, exactly, mem_powersetCard]
  constructor
  . intro h
    by_contra bad
    exact h.2 (And.intro (And.intro (subset_univ _) (by simp [h.1])) bad)
  . intro adj
    exact And.intro adj.ne (fun h => h.2 adj)

theorem countPairs (t : Finset (Finset X)) :
    ((univ.powersetCard 2) \ t).card = (missed t).edgeFinset.card := by
  have eq : (univ.powersetCard 2) \ t = (missed t).edgeFinset.image Sym2.toFinset := by
    ext d
    rw [mem_sdiff, mem_powersetCard, mem_image]
    constructor
    . intro h
      cases card_eq_two.mp h.1.2; rename_i x hx
      cases hx; rename_i y hy
      have xy := hy.1
      have eq := hy.2
      subst d
      exact Exists.intro (Sym2.mk (x,y))
        (And.intro (mem_edgeFinset.mpr ((missed t).mem_edgeSet.mpr (And.intro xy h.2)))
          Sym2.toFinset_mk_eq)
    . intro h
      cases h; rename_i e heq
      have he := heq.1
      have eq := heq.2
      subst d
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.toFinset_mk_eq]
        have adj := (missed t).mem_edgeSet.mp (mem_edgeFinset.mp he)
        exact And.intro (And.intro (subset_univ _) (by simp [adj.1])) adj.2
  rw [eq, card_image_of_injective _ twoInjective]


-- All within-class pairs, with classes as equal in size as possible.
def balanced (m g : Nat) := outside (turanGraph m (g+1))

theorem optimalPairs (m g : Nat)
    (pos : 0 < g) (more : g < Fintype.card P) (mass : Fintype.card P + 2 <= m) :
    complete P (balanced m g) g 2 /\
    forall t : Finset (Finset (Fin m)), (forall d, Membership.mem t d -> d.card <= 2) ->
      complete P t g 2 -> (balanced m g).card <= t.card := by
  rw [<- Fintype.card_fin m] at mass
  have small (d) (h : Membership.mem (balanced m g) d) : d.card <= 2 :=
    (mem_powersetCard.mp (mem_sdiff.mp h).1).2.le
  constructor
  . rw [exactTests _ _ _ pos more mass small, pairs, balanced, recover]
    exact turanGraph_cliqueFree (Nat.succ_pos g)
  . intro t valid good
    have cf := (pairs t g).mp ((exactTests _ _ _ pos more mass valid).mp good)
    have bound := cf.card_edgeFinset_le
    dsimp only at bound
    rw [Fintype.card_fin, <- card_edgeFinset_turanGraph, <- countPairs] at bound
    let allPairs : Finset (Finset (Fin m)) := univ.powersetCard 2
    have eq : ((univ.powersetCard 2) \ (balanced m g)).card =
        (turanGraph m (g+1)).edgeFinset.card := by
      rw [countPairs, balanced]
      have counts (G H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj]
          (h : G = H) : G.edgeFinset.card = H.edgeFinset.card := by
        subst H
        congr
        exact Subsingleton.elim _ _
      exact counts _ _ (recover (turanGraph m (g+1)))
    have all : HasSubset.Subset (balanced m g) allPairs :=
      fun _ h => (mem_sdiff.mp h).1
    have left := card_sdiff_add_card_inter allPairs (balanced m g)
    rw [inter_eq_right.mpr all] at left
    have right := card_sdiff_add_card_inter allPairs t
    have sub : (Inter.inter allPairs t).card <= t.card := card_le_card inter_subset_right
    rw [<- eq] at bound
    exact (Nat.le_of_add_le_add_left
      (show (allPairs \ balanced m g).card + (balanced m g).card <=
        (allPairs \ balanced m g).card + t.card from
        left.le.trans (right.ge.trans (Nat.add_le_add bound sub))))

end Audit
