import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace ExitRecords

universe u v w x

local infix:50 " SUBSET " => HasSubset.Subset
local infixl:65 " UNION " => Union.union

inductive Row
  | first | second | third
  deriving DecidableEq

open Row

abbrev Column := Row -> Bool

def majority (column : Column) : Bool :=
  if column first = column second then column first else column third

variable {I : Type u} [DecidableEq I]

def distance (sites : Finset I) (left right : I -> Bool) : Nat :=
  (sites.filter fun i => left i != right i).card

def soloSites (records : I -> Column) (sites : Finset I) (row : Row) : Finset I :=
  sites.filter fun i => records i row != majority (records i)

def soloCount (records : I -> Column) (sites : Finset I) (row : Row) : Nat :=
  (soloSites records sites row).card

def mixedCount (records : I -> Column) (sites : Finset I) : Nat :=
  soloCount records sites first + soloCount records sites second + soloCount records sites third

def pairMaximum (records : I -> Column) (sites : Finset I) : Nat :=
  max (distance sites (fun i => records i first) (fun i => records i second))
    (max (distance sites (fun i => records i first) (fun i => records i third))
      (distance sites (fun i => records i second) (fun i => records i third)))

def CommonWord (records : I -> Column) (sites : Finset I) (e : Nat) : Prop :=
  Exists fun receive : I -> Bool => forall row, distance sites (fun i => records i row) receive <= e

private theorem column_solo (column : Column) {a b : Row} (different : Ne a b) :
    Not (Ne (column a) (majority column) /\ Ne (column b) (majority column)) := by
  have h1 := Bool.eq_false_or_eq_true (column first)
  have h2 := Bool.eq_false_or_eq_true (column second)
  have h3 := Bool.eq_false_or_eq_true (column third)
  cases a <;> cases b <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> simp_all [majority]

omit [DecidableEq I] in
private theorem solo_disjoint (records : I -> Column) (sites : Finset I) {a b : Row}
    (different : Ne a b) :
    Disjoint (soloSites records sites a) (soloSites records sites b) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  simp only [soloSites, Finset.mem_filter, bne_iff_ne] at ha hb
  exact column_solo (records i) different (And.intro ha.2 hb.2)

private theorem column_pair (column : Column) {a b : Row} (different : Ne a b) :
    Ne (column a) (column b) <-> Ne (column a) (majority column) \/ Ne (column b) (majority column) := by
  have unique := column_solo column different
  by_cases h : column a = majority column
  next => simp [h, ne_comm]
  next =>
    have hb : column b = majority column := by
      by_contra hn
      exact unique (And.intro h hn)
    simp [h, hb]

theorem pair_distance (records : I -> Column) (sites : Finset I) {a b : Row}
    (different : Ne a b) :
    distance sites (fun i => records i a) (fun i => records i b) =
      soloCount records sites a + soloCount records sites b := by
  have items :
      (sites.filter fun i => records i a != records i b) =
        soloSites records sites a UNION soloSites records sites b := by
    ext i
    simp only [soloSites, Finset.mem_filter, Finset.mem_union, bne_iff_ne]
    rw [column_pair (records i) different, and_or_left]
  rw [distance, items, Finset.card_union_of_disjoint (solo_disjoint records sites different)]
  rfl

theorem mixed_count_eq (records : I -> Column) (sites : Finset I) :
    mixedCount records sites = (sites.filter fun i =>
      records i first != records i second || records i first != records i third).card := by
  have disjoint : Disjoint (soloSites records sites first UNION soloSites records sites second)
      (soloSites records sites third) := by
    rw [Finset.disjoint_union_left]
    exact And.intro (solo_disjoint records sites (by decide)) (solo_disjoint records sites (by decide))
  have items :
      soloSites records sites first UNION soloSites records sites second UNION soloSites records sites third =
        (sites.filter fun i => records i first != records i second ||
          records i first != records i third) := by
    ext i
    simp only [soloSites, Finset.mem_union, Finset.mem_filter, Bool.or_eq_true, bne_iff_ne]
    rw [column_pair (records i) (a := first) (b := second) (by decide),
      column_pair (records i) (a := first) (b := third) (by decide)]
    tauto
  rw [<- items, Finset.card_union_of_disjoint disjoint]
  rw [Finset.card_union_of_disjoint (solo_disjoint records sites (a := first) (b := second) (by decide))]
  rfl

private theorem distance_triangle (sites : Finset I) (a b receive : I -> Bool) :
    distance sites a b <= distance sites a receive + distance sites b receive := by
  have subset : (sites.filter fun i => a i != b i) SUBSET
      (sites.filter fun i => a i != receive i) UNION (sites.filter fun i => b i != receive i) := by
    intro i hi
    simp only [Finset.mem_filter, bne_iff_ne] at hi
    simp only [Finset.mem_filter, Finset.mem_union, bne_iff_ne]
    by_cases h : a i = receive i
    next => exact Or.inr (And.intro hi.1 (fun hb => hi.2 (h.trans hb.symm)))
    next => exact Or.inl (And.intro hi.1 h)
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

private theorem flip_distances (records : I -> Column) (sites flips : Finset I) {a : Row}
    (subset : flips SUBSET soloSites records sites a) (b : Row) :
    distance sites (fun i => records i b)
      (fun i => if Membership.mem flips i then !(majority (records i)) else majority (records i)) =
    if a = b then soloCount records sites b - flips.card
    else soloCount records sites b + flips.card := by
  by_cases same : a = b
  next =>
    subst b
    have items : (sites.filter fun i => records i a !=
        (if Membership.mem flips i then !(majority (records i)) else majority (records i))) =
          soloSites records sites a \ flips := by
      ext i
      by_cases hi : Membership.mem flips i
      next =>
        have hn := subset hi
        simp only [soloSites, Finset.mem_filter, bne_iff_ne] at hn
        have equal : records i a = !(majority (records i)) := by
          cases hr : records i a <;> cases hm : majority (records i) <;> simp_all
        simp [hi, equal]
      next => simp [hi, soloSites]
    rw [distance, items, Finset.card_sdiff_of_subset subset, if_pos rfl]
    rfl
  next =>
    have disjoint : Disjoint (soloSites records sites b) flips :=
      (solo_disjoint records sites (Ne.symm same)).mono_right subset
    have items : (sites.filter fun i => records i b !=
        (if Membership.mem flips i then !(majority (records i)) else majority (records i))) =
          soloSites records sites b UNION flips := by
      ext i
      by_cases hi : Membership.mem flips i
      next =>
        have hn := subset hi
        simp only [soloSites, Finset.mem_filter, bne_iff_ne] at hn
        have equal : records i b = majority (records i) := by
          by_contra hb
          exact column_solo (records i) same (And.intro hn.2 hb)
        simp [hi, hn.1, equal]
      next => simp [hi, soloSites]
    rw [distance, items, Finset.card_union_of_disjoint disjoint, if_neg same]
    rfl

theorem common_word_iff_pair_bounds (records : I -> Column) (sites : Finset I) (e : Nat) :
    CommonWord records sites e <->
      forall a b : Row, Ne a b -> soloCount records sites a + soloCount records sites b <= 2 * e := by
  constructor
  next =>
    intro common a b different
    cases common with
    | intro receive error =>
      have h := distance_triangle sites (fun i => records i a) (fun i => records i b) receive
      rw [pair_distance records sites different] at h
      have ha := error a
      have hb := error b
      omega
  next =>
    intro bounds
    by_cases all : forall r, soloCount records sites r <= e
    next => exact Exists.intro (fun i => majority (records i)) all
    next =>
      have largeRow : Exists fun a => e < soloCount records sites a := by
        by_contra h
        apply all
        intro a
        exact Nat.le_of_not_gt (fun greater => h (Exists.intro a greater))
      cases largeRow with
      | intro a large =>
        cases Finset.exists_subset_card_eq
            (s := soloSites records sites a) (n := soloCount records sites a - e) (by
              change soloCount records sites a - e <= soloCount records sites a
              omega) with
        | intro flips chosen =>
          refine Exists.intro (fun i => if Membership.mem flips i then !(majority (records i))
            else majority (records i)) ?_
          intro b
          rw [flip_distances records sites flips chosen.1 b, chosen.2]
          by_cases h : a = b
          next => subst b; simp; omega
          next =>
            simp only [if_neg h]
            have hb := bounds a b h
            omega

private def Fits (a b c e : Nat) : Prop :=
  a + b <= 2 * e /\ a + c <= 2 * e /\ b + c <= 2 * e

private theorem fits_iff (counts : Row -> Nat) (e : Nat) :
    Fits (counts first) (counts second) (counts third) e <->
      forall a b : Row, Ne a b -> counts a + counts b <= 2 * e := by
  constructor
  next =>
    intro bounds a b different
    unfold Fits at bounds
    cases a <;> cases b <;> simp_all <;> omega
  next =>
    intro bounds
    exact And.intro (bounds first second (by decide))
      (And.intro (bounds first third (by decide)) (bounds second third (by decide)))

private theorem retain_with_smallest_last (a b c e : Nat) (ca : c <= a) (cb : c <= b) :
    Exists fun p : Nat => Exists fun q : Nat => Exists fun r : Nat =>
      p <= a /\ q <= b /\ r <= c /\ Fits p q r e /\
        (a + b + c) - (p + q + r) = max (a + b - 2 * e) (a + b + c - 3 * e) := by
  by_cases enough : e <= c
  next =>
    refine Exists.intro e (Exists.intro e (Exists.intro e ?_))
    simp only [Fits, Nat.max_def]
    split <;> omega
  next =>
    refine Exists.intro (min a (2 * e - c))
      (Exists.intro (min b (2 * e - min a (2 * e - c))) (Exists.intro c ?_))
    simp only [Fits, Nat.min_def, Nat.max_def]
    split <;> split <;> split <;> omega

private theorem retain_counts (count : Row -> Nat) (e : Nat) :
    Exists fun keep : Row -> Nat =>
      (forall a : Row, keep a <= count a) /\
      (forall a b : Row, Ne a b -> keep a + keep b <= 2 * e) /\
      (count first + count second + count third) - (keep first + keep second + keep third) =
        max (max (count first + count second)
          (max (count first + count third) (count second + count third)) - 2 * e)
          (count first + count second + count third - 3 * e) := by
  let a := count first
  let b := count second
  let c := count third
  by_cases thirdSmallest : c <= a /\ c <= b
  next =>
    cases retain_with_smallest_last a b c e thirdSmallest.1 thirdSmallest.2 with
    | intro p rest =>
      cases rest with
      | intro q rest =>
        cases rest with
        | intro r result =>
          let keep : Row -> Nat | first => p | second => q | third => r
          refine Exists.intro keep (And.intro ?_ (And.intro ((fits_iff keep e).mp result.2.2.2.1) ?_))
          next => intro row; cases row; exact result.1; exact result.2.1; exact result.2.2.1
          next =>
            change a + b + c - (p + q + r) =
              max (max (a + b) (max (a + c) (b + c)) - 2 * e) (a + b + c - 3 * e)
            have d : max (a + b) (max (a + c) (b + c)) = a + b := by omega
            rw [d]
            exact result.2.2.2.2
  next =>
    by_cases secondSmallest : b <= a /\ b <= c
    next =>
      cases retain_with_smallest_last a c b e secondSmallest.1 secondSmallest.2 with
      | intro p rest =>
        cases rest with
        | intro r rest =>
          cases rest with
          | intro q result =>
            let keep : Row -> Nat | first => p | second => q | third => r
            have fit : Fits p q r e := by have h := result.2.2.2.1; unfold Fits at *; omega
            refine Exists.intro keep (And.intro ?_ (And.intro ((fits_iff keep e).mp fit) ?_))
            next => intro row; cases row; exact result.1; exact result.2.2.1; exact result.2.1
            next =>
              change a + b + c - (p + q + r) =
                max (max (a + b) (max (a + c) (b + c)) - 2 * e) (a + b + c - 3 * e)
              have d : max (a + b) (max (a + c) (b + c)) = a + c := by omega
              rw [d]
              have h := result.2.2.2.2
              omega
    next =>
      have ab : a <= b := by omega
      have ac : a <= c := by omega
      cases retain_with_smallest_last b c a e ab ac with
      | intro q rest =>
        cases rest with
        | intro r rest =>
          cases rest with
          | intro p result =>
            let keep : Row -> Nat | first => p | second => q | third => r
            have fit : Fits p q r e := by have h := result.2.2.2.1; unfold Fits at *; omega
            refine Exists.intro keep (And.intro ?_ (And.intro ((fits_iff keep e).mp fit) ?_))
            next => intro row; cases row; exact result.2.2.1; exact result.1; exact result.2.1
            next =>
              change a + b + c - (p + q + r) =
                max (max (a + b) (max (a + c) (b + c)) - 2 * e) (a + b + c - 3 * e)
              have d : max (a + b) (max (a + c) (b + c)) = b + c := by omega
              rw [d]
              have h := result.2.2.2.2
              omega

private theorem filter_loss (sites erased : Finset I) (p : I -> Bool) :
    (sites.filter fun i => p i).card <= ((sites \ erased).filter fun i => p i).card + erased.card := by
  have items : ((sites \ erased).filter fun i => p i) = (sites.filter fun i => p i) \ erased := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [items]
  exact Finset.card_le_card_sdiff_add_card

private theorem realize_counts (records : I -> Column) (sites : Finset I) (keep : Row -> Nat)
    (bounded : forall a, keep a <= soloCount records sites a) :
    Exists fun erased : Finset I => erased SUBSET sites /\
      (forall a, soloCount records (sites \ erased) a = keep a) /\
      erased.card =
        mixedCount records sites - (keep first + keep second + keep third) := by
  classical
  have available (a : Row) : Exists fun s : Finset I =>
      s SUBSET soloSites records sites a /\ s.card = soloCount records sites a - keep a :=
    Finset.exists_subset_card_eq (Nat.sub_le _ _)
  let removed (a : Row) := Classical.choose (available a)
  have chosen (a : Row) := Classical.choose_spec (available a)
  let erased := removed first UNION removed second UNION removed third
  have sub (a : Row) : removed a SUBSET sites :=
    (chosen a).1.trans (Finset.filter_subset _ _)
  have disjoint {a b : Row} (different : Ne a b) : Disjoint (removed a) (removed b) :=
    (solo_disjoint records sites different).mono (chosen a).1 (chosen b).1
  have erasedSub : erased SUBSET sites :=
    Finset.union_subset (Finset.union_subset (sub first) (sub second)) (sub third)
  refine Exists.intro erased (And.intro erasedSub (And.intro ?_ ?_))
  next =>
    intro a
    have isolated (i : I) (hi : Membership.mem (soloSites records sites a) i) :
        Membership.mem erased i <-> Membership.mem (removed a) i := by
      have other (b : Row) (different : Ne a b) : Not (Membership.mem (removed b) i) :=
        fun hb => Finset.disjoint_left.mp (solo_disjoint records sites different) hi ((chosen b).1 hb)
      cases a
      next => simp [erased, other second (by decide), other third (by decide)]
      next => simp [erased, other first (by decide), other third (by decide)]
      next => simp [erased, other first (by decide), other second (by decide)]
    have items : soloSites records (sites \ erased) a = soloSites records sites a \ removed a := by
      ext i
      by_cases h : Membership.mem (soloSites records sites a) i
      next =>
        have mem := isolated i h
        simp only [soloSites, Finset.mem_filter] at h
        simp [soloSites, Finset.mem_sdiff, h.1, mem, and_comm]
      next =>
        simp only [soloSites, Finset.mem_filter] at h
        simp only [soloSites, Finset.mem_filter, Finset.mem_sdiff]
        tauto
    rw [soloCount, items, Finset.card_sdiff_of_subset (chosen a).1, (chosen a).2]
    have bound := bounded a
    unfold soloCount at bound
    unfold soloCount
    omega
  next =>
    have last : Disjoint (removed first UNION removed second) (removed third) :=
      Finset.disjoint_union_left.mpr (And.intro (disjoint (by decide)) (disjoint (by decide)))
    change (removed first UNION removed second UNION removed third).card = _
    rw [Finset.card_union_of_disjoint last,
      Finset.card_union_of_disjoint (disjoint (a := first) (b := second) (by decide)),
      (chosen first).2, (chosen second).2, (chosen third).2]
    have h1 := bounded first
    have h2 := bounded second
    have h3 := bounded third
    unfold mixedCount
    omega

-- The erased positions are public. Bits outside the surviving sites are unused.
theorem erasure_budget_iff (records : I -> Column) (sites : Finset I) (e k : Nat) :
    (Exists fun erased : Finset I =>
      erased SUBSET sites /\ erased.card <= k /\ CommonWord records (sites \ erased) e) <->
    max (pairMaximum records sites - 2 * e) (mixedCount records sites - 3 * e) <= k := by
  constructor
  next =>
    intro existsWord
    cases existsWord with
    | intro erased witness =>
      let remain := sites \ erased
      have bounds := (common_word_iff_pair_bounds records remain e).mp witness.2.2
      have h1 := bounds first second (by decide)
      have h2 := bounds first third (by decide)
      have h3 := bounds second third (by decide)
      have htotal : mixedCount records remain <= 3 * e := by unfold mixedCount; omega
      have afterMixed := filter_loss sites erased (fun i =>
        records i first != records i second || records i first != records i third)
      rw [<- mixed_count_eq records sites, <- mixed_count_eq records remain] at afterMixed
      have pairBound (a b : Row) (different : Ne a b) :
          distance sites (fun i => records i a) (fun i => records i b) <= 2 * e + erased.card := by
        have loss := filter_loss sites erased (fun i => records i a != records i b)
        change distance sites (fun i => records i a) (fun i => records i b) <=
          distance remain (fun i => records i a) (fun i => records i b) + erased.card at loss
        rw [pair_distance records remain different] at loss
        have bound := bounds a b different
        omega
      have hpair : pairMaximum records sites <= 2 * e + erased.card := by
        unfold pairMaximum
        exact max_le (pairBound first second (by decide))
          (max_le (pairBound first third (by decide)) (pairBound second third (by decide)))
      have hk := witness.2.1
      omega
  next =>
    intro budget
    cases retain_counts (soloCount records sites) e with
    | intro keep retained =>
      cases realize_counts records sites keep retained.1 with
      | intro erased actual =>
        refine Exists.intro erased (And.intro actual.1 (And.intro ?_ ?_))
        next =>
          rw [actual.2.2]
          unfold mixedCount
          rw [retained.2.2]
          unfold pairMaximum at budget
          rw [pair_distance records sites (a := first) (b := second) (by decide),
            pair_distance records sites (a := first) (b := third) (by decide),
            pair_distance records sites (a := second) (b := third) (by decide)] at budget
          exact budget
        next =>
          apply (common_word_iff_pair_bounds records (sites \ erased) e).mpr
          intro a b different
          rw [actual.2.1 a, actual.2.1 b]
          exact retained.2.1 a b different

structure ExitModel (I : Type u) (World : Type v) (Owner : Type w) (Route : Type x) where
  sites : Finset I
  record : World -> I -> Bool
  entryOwner : I -> Owner
  routeOwners : Route -> Finset Owner
  listed : World -> Route -> Prop
  cost : World -> Route -> Nat
  duration : World -> Route -> Nat
  budget : Nat
  deadline : Nat

namespace ExitModel

variable {World : Type v} {Owner : Type w} {Route : Type x} [DecidableEq Owner]

def remaining (m : ExitModel I World Owner Route) (withdrawn : Finset Owner) : Finset I :=
  m.sites.filter fun i => Not (Membership.mem withdrawn (m.entryOwner i))

def acceptable (m : ExitModel I World Owner Route) (withdrawn : Finset Owner)
    (world : World) (route : Route) : Prop :=
  m.listed world route /\ m.cost world route <= m.budget /\
    m.duration world route <= m.deadline /\ Disjoint (m.routeOwners route) withdrawn

def compatible (m : ExitModel I World Owner Route) (withdrawn : Finset Owner) (e : Nat)
    (word : I -> Option Bool) (world : World) : Prop :=
  (forall i, (word i).isSome = true <-> Membership.mem (m.remaining withdrawn) i) /\
    distance (m.remaining withdrawn) (m.record world) (fun i => (word i).getD false) <= e

def safe (m : ExitModel I World Owner Route) (withdrawn : Finset Owner) (e : Nat)
    (policy : (I -> Option Bool) -> Option Route) : Prop :=
  forall word world, m.compatible withdrawn e word world ->
    Exists fun route => policy word = some route /\ m.acceptable withdrawn world route

omit [DecidableEq I] in
theorem safe_policy_iff_common_action (m : ExitModel I World Owner Route)
    (withdrawn : Finset Owner) (e : Nat) :
    (Exists fun policy => m.safe withdrawn e policy) <->
    forall word, (Exists fun world => m.compatible withdrawn e word world) ->
      Exists fun route => forall world, m.compatible withdrawn e word world ->
        m.acceptable withdrawn world route := by
  classical
  constructor
  next =>
    intro somePolicy word possible
    cases somePolicy with
    | intro policy safe =>
      cases possible with
      | intro world h =>
        cases safe word world h with
        | intro route picked =>
          refine Exists.intro route ?_
          intro other compatible
          cases safe word other compatible with
          | intro otherRoute otherPicked =>
            have same : route = otherRoute := Option.some.inj (picked.1.symm.trans otherPicked.1)
            rw [same]
            exact otherPicked.2
  next =>
    intro intersections
    let policy (word : I -> Option Bool) : Option Route :=
      if possible : Exists fun world => m.compatible withdrawn e word world then
        some (Classical.choose (intersections word possible))
      else none
    refine Exists.intro policy ?_
    intro word world compatible
    let possible := Exists.intro world compatible
    refine Exists.intro (Classical.choose (intersections word possible)) (And.intro ?_ ?_)
    next => simp [policy, possible]
    next => exact Classical.choose_spec (intersections word possible) world compatible

theorem common_word_after_withdrawal (m : ExitModel I Row Owner Route)
    (withdrawn : Finset Owner) (e : Nat) :
    (Exists fun word => forall row, m.compatible withdrawn e word row) <->
    CommonWord (fun i row => m.record row i) (m.remaining withdrawn) e := by
  constructor
  next =>
    intro possible
    cases possible with
    | intro word bounds =>
      exact Exists.intro (fun i => (word i).getD false) (fun row => (bounds row).2)
  next =>
    intro possible
    cases possible with
    | intro receive bounds =>
      let word (i : I) := if Membership.mem (m.remaining withdrawn) i then some (receive i) else none
      refine Exists.intro word ?_
      intro row
      constructor
      next => intro i; by_cases h : Membership.mem (m.remaining withdrawn) i <;> simp [word, h]
      next =>
        have same : distance (m.remaining withdrawn) (m.record row) (fun i => (word i).getD false) =
            distance (m.remaining withdrawn) (m.record row) receive := by
          unfold distance
          congr 1
          ext i
          by_cases h : Membership.mem (m.remaining withdrawn) i <;> simp [word, h]
        rw [same]
        exact bounds row

end ExitModel

#print axioms ExitModel.safe_policy_iff_common_action
#print axioms ExitModel.common_word_after_withdrawal
#print axioms erasure_budget_iff

end ExitRecords
