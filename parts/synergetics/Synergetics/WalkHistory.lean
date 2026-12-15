import Synergetics.WalkEarly
import Synergetics.WalkLate
import Synergetics.WalkGraph

/-!
# The sharp history depth for truncated FCC octahedra

The first two tied wall counts need one additional round only when the
start is already on the common face. The witness also records a common
inner window, used to infer symmetry from a graph with one site deleted.
-/
set_option autoImplicit false
namespace Synergetics.FCC
namespace History
variable {m : Nat} {a b c h x y z : Int}

private theorem shared_face (sa : Shape m a b c 0) (sb : Shape m x y z 0)
    (ha : x < a) (hc : z < c) (tie : 2*(m:Int)-a = z) :
    Distinguish m a b c x y z := by
  let k := z.toNat
  refine distinguish_at (n := k+2) sa sb ?_ ?_ ?_
  · simp only [Shape,depth,k] at *
    omega
  · intro h
    unfold Shape at sa sb
    simp only [Match,Fits,k] at h ⊢
    omega
  · unfold Shape at sa sb
    have e : (k:Int) = z := by unfold k; omega
    have A : stay (k+2) (box m a b c 0) = stay (k+2) (sqPlus k c b) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box sqPlus sq
      omega
    have B : stay (k+2) (box m x y z 0) =
        stay (k+2) (diagPlus k (2*(m:Int)-x) (2*(m:Int)-y)) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box diagPlus diag
      omega
    rw [A,B]
    exact late_diff k c b _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem tied (sa : Shape m a b c h) (sb : Shape m x y z h)
    (ha : x < a) (hc : z < c) (tie : 2*(m:Int)-a = h+z) :
    Distinguish m a b c x y z := by
  by_cases face : h = 0
  · subst h
    exact shared_face sa sb ha hc (by omega)
  let k := (h+z).toNat
  refine distinguish_at (n := k+1) sa sb ?_ ?_ ?_
  · simp only [Shape,depth,k] at *
    omega
  · intro _
    unfold Shape at sa sb
    simp only [Match,Fits,k]
    omega
  · unfold Shape at sa sb
    have e : (k:Int) = h+z := by unfold k; omega
    have A : stay (k+1) (box m a b c h) = stay (k+1) (sq h k) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box sq
      omega
    have B : stay (k+1) (box m x y z h) = stay (k+1) (diag h k) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box diag
      omega
    rw [A,B]
    exact Nat.ne_of_lt (two_strict k h (by omega))

private theorem different_peak (sa : Shape m a b c h) (sb : Shape m x y z h)
    (ha : x < a) : Distinguish m a b c x y z := by
  by_cases e : c = z
  · exact same_J sa sb ha e
  by_cases lt : c < z
  · by_cases first : 2*(m:Int) - a ≤ h+c
    · exact earlier_X sa sb ha first (by omega)
    exact earlier_J sa sb lt (.inr (by omega))
  by_cases first : 2*(m:Int) - a < h+z
  · exact earlier_X sa sb ha (by omega) first
  by_cases last : h+z < 2*(m:Int)-a
  · exact (earlier_J sb sa (by omega) (.inr (by omega))).symm
  exact tied sa sb ha (by omega) (by omega)

theorem canonical_comparison {g : Int} (sa : Shape m a b c h) (sb : Shape m x y z g)
    (ne : (a,b,c) ≠ (x,y,z)) : Distinguish m a b c x y z := by
  by_cases low : h < g
  · exact unequal_H sa sb low
  by_cases high : g < h
  · exact (unequal_H sb sa high).symm
  have eg : g = h := by omega
  subst g
  by_cases left : x < a
  · exact different_peak sa sb left
  by_cases right : a < x
  · exact (different_peak sb sa right).symm
  by_cases tail : c < z
  · exact earlier_J sa sb tail (.inl (by omega))
  have lt : z < c := by
    simp only [Shape,ne_eq,Prod.mk.injEq] at *
    omega
  exact (earlier_J sb sa lt (.inl (by omega))).symm

private theorem shape_exists {a b c : Nat} (hp : Canonical m (a,b,c)) :
    ∃ h, Shape m a b c h := by
  refine ⟨(3*(m:Int)-a-b-c)/2, ?_⟩
  simp only [Shape,Canonical] at *
  omega

/-- Keep the earlier bound for pairs whose total or smallest coordinate differs. -/
theorem witness_range {p q : Key} (hp : Canonical m p) (hq : Canonical m q) (hn : p ≠ q) :
    Distinguish m p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨x,y,z⟩ := q
  obtain ⟨h,sa⟩ := shape_exists hp
  obtain ⟨g,sb⟩ := shape_exists hq
  apply canonical_comparison sa sb
  simp only [ne_eq,Prod.mk.injEq] at hn ⊢
  omega

/-- A distinguishing time, with enough agreement for closed returns.
At lengths one and two the degree itself controls all such returns. -/
theorem witness {m : Nat} (_hm : 0 < m) {p q : Key}
    (hp : Canonical m p) (hq : Canonical m q) (hn : p ≠ q) :
    ∃ t ≤ depth m, walks m t (point p) ≠ walks m t (point q) ∧
      (t ≤ 2 ∨ ∀ r, Reach (t/2) r →
        (Inside m (shift (point p) r) ↔ Inside m (shift (point q) r))) := by
  obtain ⟨t,ht,ne,loc⟩ := witness_range hp hq hn
  exact ⟨t,ht.1,ne,loc⟩

end History

def HistorySeparates (m n : Nat) : Prop :=
  ∀ p q : Point, Inside m p → Inside m q →
    (∀ t ≤ n, walks m t p = walks m t q) → key p = key q

theorem history_separates {m : Nat} (hm : 0 < m) : HistorySeparates m (depth m) := by
  intro p q hp hq eq
  by_cases h : key p = key q
  · exact h
  obtain ⟨t,ht,ne,_⟩ := History.witness hm ((key_valid _ _).mpr hp) ((key_valid _ _).mpr hq) h
  exact False.elim (ne ((walks_repr m t p).symm.trans ((eq t ht).trans (walks_repr m t q))))

/-- The least history depth is exactly floor(3m/2), for all positive m. -/
theorem history_sharp {m : Nat} (hm : 0 < m) (n : Nat) :
    HistorySeparates m n ↔ depth m ≤ n := by
  constructor
  · intro h
    by_cases le : depth m ≤ n
    · exact le
    obtain ⟨p,q,hp,hq,ne,e⟩ := history_lower_bound hm (Nat.lt_of_not_ge le)
    exact False.elim (ne (h p q hp hq e))
  · intro le p q hp hq e
    exact history_separates hm p q hp hq (fun t ht => e t (Nat.le_trans ht le))

theorem history_iff_key {m : Nat} (hm : 0 < m) {p q : Point}
    (hp : Inside m p) (hq : Inside m q) :
    (∀ t ≤ depth m, walks m t p = walks m t q) ↔ key p = key q :=
  ⟨history_separates hm p q hp hq, fun h t _ => orbit_invariant m t h⟩

theorem history_iff_orbit {m : Nat} (hm : 0 < m) {p q : Point}
    (hp : Inside m p) (hq : Inside m q) :
    (∀ t ≤ depth m, walks m t p = walks m t q) ↔ SameOrbit m p q :=
  ⟨fun h => sameOrbit_of_key m (history_separates hm p q hp hq h),
   fun h t _ => h.walk_eq hp t⟩

theorem orbit_iff_key_all {m : Nat} (hm : 0 < m) {p q : Point}
    (hp : Inside m p) (hq : Inside m q) :
    SameOrbit m p q ↔ key p = key q :=
  (history_iff_orbit hm hp hq).symm.trans (history_iff_key hm hp hq)

end Synergetics.FCC
