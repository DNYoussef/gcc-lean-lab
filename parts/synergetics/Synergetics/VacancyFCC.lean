import Synergetics.Vacancy
import Synergetics.WalkGraph
import Synergetics.WalkLattice
import Synergetics.WalkWindow

/-!
# Single vacancies in an FCC truncated octahedron

Closed walks of length t can use only the first floor(t/2) layers
around their base site. This locality lets a first-exit comparison
of ordinary walk counts also distinguish single-vertex deletions.

Compare the walks left anywhere after deleting a site with
the walks starting at that site before deletion. A return trip
must allow time to get back. The half-length neighborhood bound
in the proof of [PreciadoEtAl2012], Theorem 3.4, underlies
`local_returns`. Here we compare translated membership tests.

[BallesterEtAl2006], Lemma 1 and Theorem 3, relates removal to
a discounted sum of walks. The finite recurrence from Vacancy
instead compares counts at each length. At a first discrepancy
the deletion totals change in the opposite direction by twice
the amount, subject to the local return condition.

The sharp detection claim `transfer_threshold` is conditional.
For positive size it takes `WitnessAt` as input. Each unequal
pair of canonical keys must have a distinguishing length by the
stated depth that also passes the local test.

References
[PreciadoEtAl2012] Victor M. Preciado, Moez Draief and Ali Jadbabaie.
Structural Analysis of Viral Spreading Processes in Social and Communication Networks Using
Egonets.
Preprint, version 1, 2012. arxiv:1209.0341

[BallesterEtAl2006] Coralio Ballester, Antoni Calvo-Armengol and Yves Zenou.
Who's Who in Networks. Wanted: The Key Player.
Econometrica 74, 1403-1417, 2006. doi:10.1111/j.1468-0262.2006.00709.x
-/
set_option autoImplicit false

namespace Synergetics.Vacancy

open Synergetics.FCC Synergetics.FCC.History

/-- Negate each coordinate of a displacement to reverse the move. -/
private def invStep (d : FCC.Point) : FCC.Point := (-d.1,-d.2.1,-d.2.2)

/-- Reversing a legal FCC move gives another legal move. -/
private theorem inv_move {d : FCC.Point} (hd : d ∈ moves) : invStep d ∈ moves := by
  have h : ∀ e ∈ moves, invStep e ∈ moves := by decide
  exact h _ hd

/-- A neighboring site can return to the original interior or boundary site. -/
private theorem neighbor_inverse {m : Nat} {p q : FCC.Point} (hp : Inside m p)
    (hn : q ∈ neighbors m p) : p ∈ neighbors m q := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hn).1
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨invStep d,inv_move hd,?_⟩, decide_eq_true hp⟩
  simp only [shift,invStep,Prod.ext_iff]
  omega

/-- The undirected graph with one vertex per site and one edge per contact. -/
def crystal (m : Nat) : Graph FCC.Point where
  sites := (nodes m).toFinset
  adj := fun p => (neighbors m p).toFinset
  closed := by
    intro p q _ hn
    rw [List.mem_toFinset] at hn
    rw [List.mem_toFinset,nodes_mem]
    exact of_decide_eq_true (List.mem_filter.mp hn).2
  symm := by
    intro p q hp hq
    simp only [List.mem_toFinset,nodes_mem] at hp hq ⊢
    exact ⟨neighbor_inverse hp,neighbor_inverse hq⟩

/-- The total number of t-step walks in the graph after removing a. -/
def deleted (m : Nat) (a : FCC.Point) (t : Nat) : Nat := (crystal m).remaining a t

variable {m : Nat} {p q : FCC.Point}

/-- The finite vertex set agrees with the coordinate membership test. -/
theorem mem_crystal (m : Nat) (p : FCC.Point) : p ∈ (crystal m).sites ↔ Inside m p := by
  simp only [crystal,List.mem_toFinset,nodes_mem]

/-- Distinct moves give distinct neighbors, so summing over the list counts each neighbor once. -/
theorem neigh_sum (m : Nat) (p : FCC.Point) (f : FCC.Point → Nat) :
    ∑ y ∈ (crystal m).adj p, f y = ((neighbors m p).map f).sum := by
  apply List.sum_toFinset
  apply List.Nodup.filter
  exact moves_distinct.map (by
    intro u v h
    simp only [shift,Prod.ext_iff] at h ⊢
    omega)

/-- The abstract graph recursion agrees with the lattice walk count at a valid site. -/
theorem paths_walks (hp : Inside m p) (t : Nat) : (crystal m).paths t p = walks m t p := by
  induction t generalizing p with
  | zero => simp only [Graph.paths,walks,if_pos hp]
  | succ t ih =>
    rw [Graph.paths, neigh_sum,neighbor_step hp]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    exact ih (of_decide_eq_true (List.mem_filter.mp hy).2)

/-- Applying the same symmetry to both endpoints preserves the count of walks between them. -/
private theorem hit_action {f g : FCC.Point → FCC.Point} (h : IsAction m f g)
    (hp : Inside m p) (hq : Inside m q) (t : Nat) :
    (crystal m).hit (f p) t (f q) = (crystal m).hit p t q := by
  induction t generalizing q with
  | zero =>
    have e : f q = f p ↔ q = p := by
      constructor
      · intro he
        exact (h _ hq).2.1.symm.trans ((congrArg g he).trans (h _ hp).2.1)
      · exact congrArg f
    simp only [Graph.hit,e]
  | succ t ih =>
    rw [Graph.hit,Graph.hit,neigh_sum,neigh_sum,
      ← perm_sum ((h _ hq).2.2.map ((crystal m).hit (f p) t)),List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y hy
    exact ih (of_decide_eq_true (List.mem_filter.mp hy).2)

/-- Deleting any two sites in the same orbit leaves equal walk totals at every length. -/
theorem deleted_invariant (hp : Inside m p) (hq : Inside m q)
    (h : SameOrbit m p q) (t : Nat) : deleted m p t = deleted m q t := by
  -- Orbit symmetry preserves returns as well as unrestricted endpoint counts.
  have r (i : Nat) (_ : i ≤ t) : (crystal m).returns p i = (crystal m).returns q i := by
    obtain ⟨_,_,a,_,rfl,_⟩ := h
    exact (hit_action a hp hp i).symm
  apply ((crystal m).history_iff ((mem_crystal m p).mpr hp)
      ((mem_crystal m q).mpr hq) t r).mp _ t (by omega)
  intro i _
  rw [paths_walks hp,paths_walks hq]
  exact h.walk_eq hp i

/-- Count walks from a displaced point back to the base, assigning zero to points outside the crystal.
-/
private def toOrigin (m : Nat) (p : FCC.Point) (t : Nat) (u : FCC.Point) : Nat :=
  if Inside m (shift p u) then (crystal m).hit p t (shift p u) else 0

/-- At length zero only displacement zero can reach the base. -/
private theorem from_zero (hp : Inside m p) (u : FCC.Point) :
    toOrigin m p 0 u = if u = (0,0,0) then 1 else 0 := by
  have e : shift p u = p ↔ u = (0,0,0) := by
    simp only [shift,Prod.ext_iff]
    omega
  by_cases hu : u = (0,0,0)
  · simp only [toOrigin, e.mpr hu, if_pos hp, Graph.hit, if_pos rfl, if_true, if_pos hu]
  · simp only [toOrigin, Graph.hit,e,if_neg hu,ite_self]

/-- Sum over one more move in displacement coordinates, retaining the membership test. -/
private theorem origin_step (m : Nat) (p : FCC.Point) (t : Nat) (u : FCC.Point) :
    toOrigin m p (t+1) u = if Inside m (shift p u) then
      (moves.map fun d => toOrigin m p t (shift d u)).sum else 0 := by
  -- Keep all twelve possible moves and let outside endpoints contribute zero.
  have eq (l : List FCC.Point) :
      ((((l.map (shift (shift p u))).filter fun x => decide (Inside m x)).map
       ((crystal m).hit p t))).sum = (l.map fun d => toOrigin m p t (shift d u)).sum := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      have a : shift p (shift d u) = shift (shift p u) d := by
        simp only [shift,Prod.mk.injEq]
        omega
      rw [List.map_cons,List.filter_cons,List.map_cons,List.sum_cons]
      simp only [toOrigin,a,decide_eq_true_eq] at ih ⊢
      split <;> simp only [List.map_cons,List.sum_cons,ih,zero_add]
  unfold toOrigin
  rw [Graph.hit,neigh_sum]
  exact congrArg (fun z => if Inside m (shift p u) then z else 0) (eq moves)

/-- A displacement beyond the length bound cannot return to the base in time. -/
private theorem origin_zero (hp : Inside m p) {t : Nat} {u : FCC.Point} (hu : ¬Reach t u) :
    toOrigin m p t u = 0 := by
  induction t generalizing u with
  | zero =>
    rw [from_zero hp,if_neg (show u ≠ (0,0,0) from fun h => hu (h ▸ reach_zero _))]
  | succ t ih =>
    rw [origin_step]
    split
    · have z : (moves.map fun d => toOrigin m p t (shift d u)) =
          moves.map (fun _ => (0:Nat)) := by
        apply List.map_congr_left
        intro d hd
        apply ih
        intro hv
        have g := reach_step hv (inv_move hd)
        have e : shift (invStep d) (shift d u) = u := by
          simp only [shift,invStep,Prod.ext_iff]
          omega
        rw [e] at g
        exact hu g
      rw [z]
      rfl
    · rfl

/-- Compare the remaining trips home using the outward and return lengths together. -/
private theorem origin_agree (hp : Inside m p) (hq : Inside m q) {n : Nat}
    (h : ∀ r, Reach (n/2) r → (Inside m (shift p r) ↔ Inside m (shift q r)))
    {t i : Nat} (ht : t+i ≤ n) {u : FCC.Point} (hu : Reach i u) :
    toOrigin m p t u = toOrigin m q t u := by
  induction t generalizing i u with
  | zero => rw [from_zero hp,from_zero hq]
  | succ t ih =>
    -- Either the walk is too short to return, or one of the two legs gives a half-length bound.
    by_cases hv : Reach (t+1) u
    · have near : Reach (n/2) u := by
        by_cases hi : i ≤ n/2
        · exact hu.mono hi
        · exact hv.mono (by omega)
      rw [origin_step,origin_step]
      by_cases hx : Inside m (shift p u)
      · rw [if_pos hx,if_pos ((h u near).mp hx)]
        apply congrArg List.sum
        apply List.map_congr_left
        intro d hd
        exact ih (i := i+1) (by omega) (reach_step hu hd)
      · rw [if_neg hx,if_neg (fun hy => hx ((h u near).mpr hy))]
    · rw [origin_zero hp hv,origin_zero hq hv]

/-- A closed i-step walk stays in the displacement ball of radius floor(i/2). -/
theorem local_returns (hp : Inside m p) (hq : Inside m q) {n : Nat}
    (h : ∀ r, Reach (n/2) r → (Inside m (shift p r) ↔ Inside m (shift q r))) :
    ∀ i ≤ n, (crystal m).returns p i = (crystal m).returns q i := by
  intro i hi
  have e := origin_agree hp hq h (t := i) (i := 0) (by omega) (reach_zero 0)
  simpa only [toOrigin,show ∀ a, shift a (0,0,0) = a by intro a; simp [shift],
    if_pos hp,if_pos hq] using e

/-- Equality of the global histories after deleting the respective sites. -/
def SameDeletion (m n : Nat) (p q : FCC.Point) : Prop :=
  ∀ t ≤ n, deleted m p t = deleted m q t

/-- Equality of the rooted histories before deletion. -/
def SameWalk (m n : Nat) (p q : FCC.Point) : Prop :=
  ∀ t ≤ n, walks m t p = walks m t q

/-- Sufficient condition for identical closed returns, except that in the
first two rounds equality of the first count also gives equal degrees. -/
def LocalTest (m t : Nat) (p q : FCC.Point) : Prop :=
  t ≤ 2 ∨ ∀ r, Reach (t/2) r → (Inside m (shift p r) ↔ Inside m (shift q r))

/-- Return counts agree at lengths zero and one for any two valid sites. -/
private theorem returns_one (hp : Inside m p) (hq : Inside m q) :
    ∀ i ≤ 1, (crystal m).returns p i = (crystal m).returns q i := by
  apply local_returns hp hq
  intro r hr
  have : r = (0,0,0) := reach_start hr
  simp only [this,show ∀ a, shift a (0,0,0) = a by intro a; simp [shift],hp,hq]

/-- The short-length or neighborhood test lets rooted and deletion histories detect the same pairs. -/
theorem deletion_local {n : Nat} (hp : Inside m p) (hq : Inside m q)
    (test : LocalTest m n p q) : SameDeletion m n p q ↔ SameWalk m n p q := by
  have pa := (mem_crystal m _).mpr hp
  have pb := (mem_crystal m _).mpr hq
  -- Reduce the equivalence to matching return counts.
  have tr (j : Nat) (hr : ∀ i ≤ j, (crystal m).returns p i = (crystal m).returns q i) :
      SameDeletion m j p q ↔ SameWalk m j p q := by
    simpa only [SameDeletion,deleted,SameWalk,paths_walks hp,paths_walks hq] using
      ((crystal m).history_iff pa pb j hr).symm
  rcases test with small | near
  · have hr := returns_one hp hq
    by_cases h1 : n ≤ 1
    · exact tr n (fun i hi => hr i (by omega))
    -- At length two a return count equals the degree, already tested at length one.
    by_cases he : SameWalk m 1 p q
    · apply tr
      intro i hi
      by_cases h : i ≤ 1
      · exact hr i h
      have e : i = 2 := by omega
      rw [e,(crystal m).returns_two pa,(crystal m).returns_two pb,paths_walks hp,paths_walks hq]
      exact he 1 (by omega)
    · constructor
      · intro h
        exact False.elim (he ((tr 1 hr).mp (fun i hi => h i (by omega))))
      · intro h
        exact False.elim (he (fun i hi => h i (by omega)))
  · exact tr n (local_returns hp hq near)

/-- With the local test and earlier agreement, adding twice the rooted count equalizes deletion totals.
-/
theorem deletion_difference {n : Nat} (hp : Inside m p) (hq : Inside m q)
    (test : LocalTest m n p q) (prev : ∀ i < n, walks m i p = walks m i q) :
    deleted m p n + 2 * walks m n p = deleted m q n + 2 * walks m n q := by
  have pa := (mem_crystal m _).mpr hp
  have pb := (mem_crystal m _).mpr hq
  unfold deleted
  rw [← paths_walks hp,← paths_walks hq]
  -- Invoke the finite graph identity after converting the lattice counts.
  apply (crystal m).difference pa pb
  · rcases test with small | near
    · intro i hi
      by_cases h : i ≤ 1
      · exact returns_one hp hq i h
      have e : i = 2 := by omega
      rw [e,(crystal m).returns_two pa,(crystal m).returns_two pb,paths_walks hp,paths_walks hq]
      exact prev 1 (by omega)
    · exact local_returns hp hq near
  · intro i hi
    rw [paths_walks hp,paths_walks hq]
    exact prev i hi

/-- A shorter comparison requires no larger neighborhood. -/
private theorem LocalTest.mono {n t : Nat} (h : LocalTest m t p q) (hn : n ≤ t) :
    LocalTest m n p q := by
  rcases h with small | near
  · exact .inl (by omega)
  · exact .inr (fun r hr => near r (hr.mono (by omega)))

/-- A single unequal walk count at an admissible comparison time is
enough to transfer all history tests, including the earlier rounds. -/
theorem deletion_from_witness (hp : Inside m p) (hq : Inside m q) {t : Nat}
    (hd : walks m t p ≠ walks m t q) (ht : LocalTest m t p q) (n : Nat) :
    SameDeletion m n p q ↔ SameWalk m n p q := by
  -- Before the witness use the smaller local test. After it both histories already differ.
  by_cases h : n ≤ t
  · exact deletion_local hp hq (ht.mono h)
  constructor
  · intro he
    exact False.elim (hd ((deletion_local hp hq ht).mp (fun i hi => he i (by omega)) t (by omega)))
  · intro he
    exact False.elim (hd (he t (by omega)))

/-- The transfer theorems assume a geometric witness for each distinct canonical pair.
A first-exit argument would need to supply the separating length and the local test. -/
def WitnessAt (m : Nat) : Prop :=
  ∀ {x y : Key}, Canonical m x → Canonical m y → x ≠ y →
    ∃ t ≤ depth m, walks m t (point x) ≠ walks m t (point y) ∧
      LocalTest m t (point x) (point y)

/-- Move a history equivalence on canonical representatives back to the original sites. -/
private theorem transport {n : Nat} (hp : Inside m p) (hq : Inside m q)
    (f : SameDeletion m n (point (key p)) (point (key q)) ↔
         SameWalk m n (point (key p)) (point (key q))) :
    SameDeletion m n p q ↔ SameWalk m n p q := by
  have cn := (key_valid _ _).mpr hp
  have dn := (key_valid _ _).mpr hq
  -- Both deletion totals and rooted counts survive passage to the representative.
  have u := deleted_invariant hp (point_valid cn) (sameOrbit_of_key m (key_point cn).symm)
  have v := deleted_invariant hq (point_valid dn) (sameOrbit_of_key m (key_point dn).symm)
  constructor
  · intro h i hi
    rw [walks_repr m i p, walks_repr m i q]
    apply f.mp _ i hi
    intro j hj
    rw [← u,← v]
    exact h j hj
  · intro h i hi
    rw [u,v]
    apply f.mpr _ i hi
    intro j hj
    rw [← walks_repr,← walks_repr]
    exact h j hj

/-- A witness for each distinct canonical pair transfers history equivalence to all valid sites and
lengths. -/
theorem transfer_histories (geo : WitnessAt m) (hp : Inside m p) (hq : Inside m q)
    (n : Nat) : SameDeletion m n p q ↔ SameWalk m n p q := by
  by_cases e : key p = key q
  · exact ⟨fun _ i _ => orbit_invariant m i e,
      fun _ i _ => deleted_invariant hp hq (sameOrbit_of_key m e) i⟩
  have cn := (key_valid _ _).mpr hp
  have dn := (key_valid _ _).mpr hq
  obtain ⟨t,_,d,h⟩ := geo cn dn e
  exact transport hp hq (deletion_from_witness (point_valid cn) (point_valid dn) d h n)

/-- Under the witness assumption, equality of deletion histories through the depth is equivalent to
equal keys. -/
theorem transfer_keys (geo : WitnessAt m) (hp : Inside m p) (hq : Inside m q) :
    SameDeletion m (depth m) p q ↔ key p = key q := by
  constructor
  · intro h
    have e := (transfer_histories geo hp hq (depth m)).mp h
    by_contra ne
    obtain ⟨t,ht,d,_⟩ := geo ((key_valid _ _).mpr hp) ((key_valid _ _).mpr hq) ne
    apply d
    rw [← walks_repr,← walks_repr]
    exact e t ht
  · intro h i _
    exact deleted_invariant hp hq (sameOrbit_of_key m h) i

/-- Deletion histories through length n determine the key of every valid site. -/
def Detects (m n : Nat) : Prop :=
  ∀ p q, Inside m p → Inside m q → SameDeletion m n p q → key p = key q

/-- For positive size and the witness assumption, precisely the lengths at least the depth suffice for
detection. -/
theorem transfer_threshold (geo : WitnessAt m) (hm : 0 < m) (n : Nat) :
    Detects m n ↔ depth m ≤ n := by
  constructor
  -- Below the depth, a pair with identical rooted histories also escapes deletion detection.
  · intro h
    by_contra he
    obtain ⟨a,b,ha,hb,d,r⟩ := history_lower_bound hm (show n < depth m by omega)
    exact d (h _ _ ha hb ((transfer_histories geo ha hb n).mpr r))
  · intro hn a b ha hb e
    exact (transfer_keys geo ha hb).mp (fun i hi => e i (by omega))


/-- At the first unequal rooted count, the total on the graph with a
vacancy changes by exactly negative twice that difference. This statement
does not constrain the sign or size of differences at later rounds. -/
theorem transfer_difference (geo : WitnessAt m) (hp : Inside m p) (hq : Inside m q)
    {n : Nat} (prev : ∀ i < n, walks m i p = walks m i q)
    (diff : walks m n p ≠ walks m n q) :
    deleted m p n + 2 * walks m n p = deleted m q n + 2 * walks m n q := by
  have cn := (key_valid _ _).mpr hp
  have dn := (key_valid _ _).mpr hq
  have ne : key p ≠ key q := fun eq => diff (orbit_invariant m _ eq)
  obtain ⟨t,_,d,h⟩ := geo cn dn ne
  -- A distinguishing witness cannot occur before the first difference.
  have ht : n ≤ t := by
    by_contra hlt
    apply d
    rw [← walks_repr,← walks_repr]
    exact prev t (by omega)
  rw [deleted_invariant hp (point_valid cn) (sameOrbit_of_key m (key_point cn).symm),
      deleted_invariant hq (point_valid dn) (sameOrbit_of_key m (key_point dn).symm),
      walks_repr m n p,walks_repr m n q]
  apply deletion_difference (point_valid cn) (point_valid dn) (h.mono ht)
  intro i hi
  rw [← walks_repr,← walks_repr]
  exact prev i hi

end Synergetics.Vacancy
