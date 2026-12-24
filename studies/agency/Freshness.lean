import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

set_option autoImplicit false
noncomputable section
namespace Freshness
open Finset

variable {A B C : Type}
-- Only the items in s must be covered. Each token serves at most one item.
def Fits (s : Finset A) (E : A -> Finset B) : Prop :=
  exists f : {x // Membership.mem s x} -> B, Function.Injective f /\
    forall a, Membership.mem (E a.val) (f a)

section Count
variable [DecidableEq A] [DecidableEq B]

theorem count (s : Finset A) (E : A -> Finset B) :
    Fits s E <-> forall w : Finset A, HasSubset.Subset w s -> w.card <= (w.biUnion E).card := by
  unfold Fits
  rw [<- all_card_le_biUnion_card_iff_existsInjective' (fun x : {a // Membership.mem s a} => E x.val)]
  constructor
  . intro h w sub
    let f : {a // Membership.mem w a} -> {a // Membership.mem s a} :=
      fun x => Subtype.mk x.val (sub x.property)
    have inj : Function.Injective f := by
      intro x y xy
      have eq := congrArg Subtype.val xy
      exact Subtype.ext eq
    have lo := h (w.attach.image f)
    rw [card_image_of_injective _ inj, card_attach] at lo
    refine lo.trans (card_le_card (biUnion_subset.mpr ?_))
    intro a ha
    cases mem_image.mp ha; rename_i b hbb; have hb := hbb.2
    subst a
    exact subset_biUnion_of_mem E b.property
  . intro h w
    have sub : HasSubset.Subset (w.image Subtype.val) s := by
      intro x hx
      cases mem_image.mp hx; rename_i b hbb; have hb := hbb.2
      rw [<- hb]; exact b.property
    have lo := h _ sub
    rw [card_image_of_injective _ Subtype.val_injective] at lo
    refine lo.trans (card_le_card (biUnion_subset.mpr ?_))
    intro a ha
    cases mem_image.mp ha; rename_i b hbb; have hb := hbb.1; have eq := hbb.2
    subst a
    exact subset_biUnion_of_mem (fun x : {a // Membership.mem s a} => E x.val) hb

theorem restrict {s w : Finset A} {E : A -> Finset B}
    (h : Fits s E) (sub : HasSubset.Subset w s) : Fits w E := by
  apply (count w E).mpr
  exact fun v hv => (count s E).mp h v (Finset.Subset.trans hv sub)

variable [DecidableEq C]

omit [DecidableEq A] in
theorem pool (s : Finset A) (E : A -> Finset B) (F : A -> Finset C) :
    s.biUnion (fun a => (E a).disjSum (F a)) = (s.biUnion E).disjSum (s.biUnion F) := by
  ext z
  cases z <;> simp [mem_biUnion]

theorem split (s : Finset A) (E : A -> Finset B) (F : A -> Finset C) :
    Fits s (fun a => (E a).disjSum (F a)) <->
      exists d : Finset A, HasSubset.Subset d s /\ Fits d E /\ Fits (SDiff.sdiff s d) F := by
  constructor
  . intro h0; cases h0; rename_i f good; have inj := good.1; have ok := good.2
    let left (a : A) := exists h : Membership.mem s a, (f (Subtype.mk a h)).isLeft = true
    classical
    let d := s.filter left
    have ds : HasSubset.Subset d s := filter_subset _ _
    refine Exists.intro d (And.intro ds (And.intro ?_ ?_))
    . let g : {x // Membership.mem d x} -> {a // Membership.mem s a} :=
        fun a => Subtype.mk a.val (ds a.property)
      have hg (a) : (f (g a)).isLeft = true := by
        cases (mem_filter.mp a.property).2; rename_i h
        exact h
      refine Exists.intro (fun a => (f (g a)).getLeft (hg a)) (And.intro ?_ ?_)
      . intro a b h
        have eq := congrArg (@Sum.inl B C) h
        simp only [Sum.inl_getLeft] at eq
        have he := congrArg Subtype.val (inj eq)
        exact Subtype.ext he
      . intro a
        have h := ok (g a)
        rw [<- Sum.inl_getLeft _ (hg a)] at h
        exact inl_mem_disjSum.mp h
    . let g : {x // Membership.mem (SDiff.sdiff s d) x} -> {a // Membership.mem s a} :=
        fun a => Subtype.mk a.val (mem_sdiff.mp a.property).1
      have hg (a) : (f (g a)).isRight = true := by
        have hh := mem_sdiff.mp a.property
        by_contra hn
        apply hh.2
        refine mem_filter.mpr (And.intro hh.1 (Exists.intro hh.1 ?_))
        change (f (g a)).isLeft = true
        simpa using hn
      refine Exists.intro (fun a => (f (g a)).getRight (hg a)) (And.intro ?_ ?_)
      . intro a b h
        have eq := congrArg (@Sum.inr B C) h
        simp only [Sum.inr_getRight] at eq
        have he := congrArg Subtype.val (inj eq)
        exact Subtype.ext he
      . intro a
        have h := ok (g a)
        rw [<- Sum.inr_getRight _ (hg a)] at h
        exact inr_mem_disjSum.mp h
  . intro h; cases h; rename_i d h0; have ed := h0.2.1; have fd := h0.2.2
    apply (count _ _).mpr
    intro w hw
    have a := (count _ _).mp ed (Inter.inter w d) inter_subset_right
    have b := (count _ _).mp fd (SDiff.sdiff w d) (sdiff_subset_sdiff hw (Finset.Subset.refl d))
    have l := a.trans (card_le_card (biUnion_subset_biUnion_of_subset_left E inter_subset_left))
    have r := b.trans (card_le_card (biUnion_subset_biUnion_of_subset_left F sdiff_subset))
    rw [pool,card_disjSum]
    have eq := card_sdiff_add_card_inter w d
    omega

-- Adding k dummy tokens lets a matching leave k items unassigned.
theorem exception (s : Finset A) (E : A -> Finset B) (k : Nat) :
    (exists d : Finset A, HasSubset.Subset d s /\ Fits d E /\ (SDiff.sdiff s d).card <= k) <->
      forall w : Finset A, HasSubset.Subset w s -> w.card <= (w.biUnion E).card + k := by
  let F := fun (_ : A) => (univ : Finset (Fin k))
  have fillers (u : Finset A) : Fits u F <-> u.card <= k := by
    rw [count]
    constructor
    . intro h
      have hh := (h u (Finset.Subset.refl u)).trans (card_le_univ _)
      simpa using hh
    . intro h w sub
      by_cases ne : w.Nonempty
      . cases ne; rename_i x hx
        have all := subset_biUnion_of_mem F hx
        refine (card_le_card sub).trans (h.trans ?_)
        simpa [F] using card_le_card all
      . simp [not_nonempty_iff_eq_empty.mp ne]
  simp_rw [<- fillers]
  rw [<- split,count]
  simp_rw [pool,card_disjSum]
  constructor
  . intro h w sub
    have lim : (w.biUnion F).card <= k := by simpa using card_le_univ (w.biUnion F)
    exact (h w sub).trans (Nat.add_le_add_left lim _)
  . intro h w sub
    by_cases ne : w.Nonempty
    . cases ne; rename_i x hx
      have lim : k <= (w.biUnion F).card := by
        simpa [F] using card_le_card (subset_biUnion_of_mem F hx)
      exact (h w sub).trans (Nat.add_le_add_left lim _)
    . simp [not_nonempty_iff_eq_empty.mp ne]

def secureCount (s : Finset A) (E : A -> Finset B) (k : Nat) : Prop :=
  forall d : Finset A, Fits d E -> k <= (SDiff.sdiff s d).card

-- The defect form of Hall's theorem expressed as a lower bound on survivors.
theorem margin (s : Finset A) (E : A -> Finset B) (k : Nat) :
    secureCount s E k <->
      exists w : Finset A, HasSubset.Subset w s /\ k + (w.biUnion E).card <= w.card := by
  constructor
  . intro h
    cases k with
    | zero => exact Exists.intro {} (And.intro (empty_subset s) (by simp))
    | succ p =>
      by_contra bad
      have all : forall w : Finset A, HasSubset.Subset w s ->
          w.card <= (w.biUnion E).card + p := by
        intro w sub
        by_contra big
        exact bad (Exists.intro w (And.intro sub (by omega)))
      cases (exception s E p).mpr all
      rename_i d hd
      exact Nat.not_succ_le_self _ ((h d hd.2.1).trans hd.2.2)
  . intro h d hd
    cases h; rename_i w hw
    have lost := ((count _ _).mp hd (Inter.inter w d) inter_subset_right).trans
      (card_le_card (biUnion_subset_biUnion_of_subset_left E inter_subset_left))
    have rest := card_le_card (sdiff_subset_sdiff hw.1 (Finset.Subset.refl d))
    have total := card_sdiff_add_card_inter w d
    have bound := hw.2
    omega

-- Later checks expose a slot to fewer remaining failure opportunities.
theorem cutoff (s : Finset A) (stamp : A -> Nat) (later : Nat -> Finset B)
    (h : Antitone later) (k : Nat) :
    secureCount s (fun a => later (stamp a)) k <->
      exists t : Nat, Or (k + (later t).card <= (s.filter fun a => t <= stamp a).card) (k = 0) := by
  rw [margin]
  constructor
  . intro hh; cases hh; rename_i w hw
    by_cases ne : w.Nonempty
    . cases exists_min_image w stamp ne; rename_i a ha
      refine Exists.intro (stamp a) (Or.inl ?_)
      have low := card_le_card (subset_biUnion_of_mem (fun x => later (stamp x)) ha.1)
      have sub : HasSubset.Subset w (s.filter fun z => stamp a <= stamp z) :=
        fun x hx => mem_filter.mpr (And.intro (hw.1 hx) (ha.2 x hx))
      exact ((Nat.add_le_add_left low k).trans hw.2).trans (card_le_card sub)
    . have eq := not_nonempty_iff_eq_empty.mp ne
      have up := hw.2
      rw [eq,card_empty] at up
      exact Exists.intro 0 (Or.inr (by omega))
  . intro ht; cases ht; rename_i t limit
    cases limit with
    | inr zero => exact Exists.intro {} (And.intro (empty_subset s) (by simp [zero]))
    | inl ok =>
      refine Exists.intro (s.filter fun z => t <= stamp z)
        (And.intro (filter_subset _ _) (le_trans (Nat.add_le_add_left ?_ k) ok))
      apply card_le_card
      exact biUnion_subset.mpr (fun _ ha => h (mem_filter.mp ha).2)

variable {P : Type} [Finite P]

def ready (menu : P -> Finset A) (E : A -> Finset B) : Prop :=
  forall d : Finset A, Fits d E ->
    exists f : P -> A, Function.Injective f /\
      forall p, Membership.mem (SDiff.sdiff (menu p) d) (f p)

-- Apply marriage after the observed failures. Each group may have its own witness.
omit [DecidableEq B] in
theorem allGroups (menu : P -> Finset A) (E : A -> Finset B) :
    ready menu E <-> forall g : Finset P, g.Nonempty ->
      secureCount (g.biUnion menu) E g.card := by
  have eq (g : Finset P) (d : Finset A) :
      g.biUnion (fun p => SDiff.sdiff (menu p) d) =
        SDiff.sdiff (g.biUnion menu) d := by
    ext a
    simp only [mem_biUnion,mem_sdiff]
    constructor
    . intro hp; cases hp; rename_i p h
      exact And.intro (Exists.intro p (And.intro h.1 h.2.1)) h.2.2
    . intro h; have nd := h.2; cases h.1; rename_i p hp
      exact Exists.intro p (And.intro hp.1 (And.intro hp.2 nd))
  constructor
  . intro h g _ d hd
    rw [<- eq]
    exact (all_card_le_biUnion_card_iff_existsInjective' _).mpr (h d hd) g
  . intro h d hd
    apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
    intro g
    rw [eq]
    by_cases hg : g.Nonempty
    . exact h g hg d hd
    . simp [not_nonempty_iff_eq_empty.mp hg]

theorem freshService (menu : P -> Finset A) (stamp : A -> Nat) (later : Nat -> Finset B)
    (h : Antitone later) :
    ready menu (fun a => later (stamp a)) <-> forall g : Finset P, g.Nonempty ->
      exists t : Nat, g.card + (later t).card <=
        ((g.biUnion menu).filter fun a => t <= stamp a).card := by
  rw [allGroups]
  constructor
  . intro r g hg
    cases (cutoff _ stamp later h g.card).mp (r g hg)
    rename_i t ht
    exact Exists.intro t (ht.resolve_right (Nat.ne_of_gt (card_pos.mpr hg)))
  . intro r g hg
    cases r g hg; rename_i t ht
    exact (cutoff _ stamp later h g.card).mpr (Exists.intro t (Or.inl ht))

-- For two possible states, each recorded value has a date in common.
-- Incorrect values in a state need distinct, compatible error tokens.
def differences {V : Type} [DecidableEq V] (s : Finset A) (a b : A -> V) :=
  s.filter fun x => Not (a x = b x)

variable {V : Type} [DecidableEq V]
def commonRecord (s : Finset A) (a b : A -> V)
    (E : A -> Finset B) (F : A -> Finset C) : Prop :=
  exists y : A -> V, Fits (differences s a y) E /\ Fits (differences s b y) F

theorem poolErrors (s : Finset A) (a b : A -> V)
    (E : A -> Finset B) (F : A -> Finset C) :
    commonRecord s a b E F <->
      Fits (differences s a b) (fun x => (E x).disjSum (F x)) := by
  rw [split]
  constructor
  . intro h; cases h; rename_i y hy
    let d := Inter.inter (differences s a b) (differences s a y)
    refine Exists.intro d (And.intro inter_subset_left
      (And.intro (restrict hy.1 inter_subset_right) (restrict hy.2 ?_)))
    intro x hx
    have ht := mem_sdiff.mp hx
    have hd := mem_filter.mp ht.1
    apply mem_filter.mpr
    refine And.intro hd.1 ?_
    intro hby
    apply ht.2
    exact mem_inter.mpr (And.intro ht.1
      (mem_filter.mpr (And.intro hd.1 (fun hay => hd.2 (hay.trans hby.symm)))))
  . intro h; cases h; rename_i d hd
    let y := fun x => if Membership.mem d x then b x else a x
    refine Exists.intro y (And.intro (restrict hd.2.1 ?_) (restrict hd.2.2 ?_))
    . intro x hx
      by_contra nx
      exact (mem_filter.mp hx).2 (by simp [y,nx])
    . intro x hx
      have ht := mem_filter.mp hx
      have nx : Not (Membership.mem d x) := fun h => ht.2 (by simp [y,h])
      apply mem_sdiff.mpr
      refine And.intro (mem_filter.mpr (And.intro ht.1 ?_)) nx
      intro eq
      exact ht.2 (by simp [y,nx,eq])

theorem positive (s : Finset A) (E : A -> Finset B) :
    secureCount s E 1 <-> Not (Fits s E) := by
  constructor
  . intro h hs
    have bound := h s hs
    simp at bound
  . intro h d hd
    apply card_pos.mpr
    by_contra empty
    exact h (restrict hd (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty)))

-- The two sides may have different budgets. Neither the ages nor the values
-- need be independent across sources.
theorem freshDistinction (s : Finset A) (a b : A -> V) (stamp : A -> Nat)
    (E : Nat -> Finset B) (F : Nat -> Finset C) (e : Antitone E) (f : Antitone F) :
    Not (commonRecord s a b (fun x => E (stamp x)) (fun x => F (stamp x))) <->
      exists t : Nat, (E t).card + (F t).card <
        ((differences s a b).filter fun x => t <= stamp x).card := by
  let poolAt (t) := (E t).disjSum (F t)
  have mono : Antitone poolAt := by
    intro i j ij
    apply disjSum_subset.mpr
    simpa [poolAt] using And.intro (e ij) (f ij)
  rw [poolErrors, <- positive, cutoff _ stamp poolAt mono 1]
  simp [poolAt,card_disjSum, Nat.add_comm 1, Nat.succ_le_iff]

end Count
end Freshness
