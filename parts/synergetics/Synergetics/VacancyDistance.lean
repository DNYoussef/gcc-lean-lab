
import Synergetics.VacancyFCC

/-!
# Endpoint restrictions for two vacancies

Each move changes a coordinate by at most one. If a walk cannot yet have
visited both candidate vacancies, the losses caused by deleting the two
sites are additive.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

variable {m : Nat} {p q : FCC.Point}

theorem hit_far {t : Nat} (h : q.1 + (t:Int) < p.1) :
    (crystal m).hit q t p = 0 := by
  induction t generalizing p with
  | zero =>
    have e : p ≠ q := by intro he; subst p; omega
    simp only [Graph.hit, if_neg e]
  | succ t ih =>
    rw [Graph.hit]
    apply Finset.sum_eq_zero
    intro x hx
    change x ∈ (neighbors m p).toFinset at hx
    rw [List.mem_toFinset] at hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    have hr := History.reach_step (History.reach_zero 0) hd
    simp only [History.Reach,shift,Int.add_zero] at hr
    apply ih
    simp only [shift]
    omega

/-- Two unordered pairs in the same orbit of the intact graph. -/
def PairOrbit (m : Nat) (a b c d : FCC.Point) : Prop :=
  ∃ f g, IsAction m f g ∧ IsAction m g f ∧
    ((f a = c ∧ f b = d) ∨ (f a = d ∧ f b = c))

private theorem hit_bijection {f g : FCC.Point → FCC.Point} (h : IsAction m f g)
    (hp : Inside m p) (hq : Inside m q) (n : Nat) :
    (crystal m).hit (f q) n (f p) = (crystal m).hit q n p := by
  induction n generalizing p with
  | zero =>
    have iff' : f p = f q ↔ p = q :=
      ⟨fun e => ((h _ hp).2.1.symm.trans (congrArg g e)).trans (h _ hq).2.1, congrArg f⟩
    simp only [Graph.hit,iff']
  | succ n ih =>
    have perm := ((h _ hp).2.2).map ((crystal m).hit (f q) n)
    rw [Graph.hit,Graph.hit,neigh_sum,neigh_sum,← perm_sum perm,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact ih (of_decide_eq_true (List.mem_filter.mp hx).2)

theorem PairOrbit.hit {a b c d : FCC.Point} (h : PairOrbit m a b c d)
    (ha : Inside m a) (hb : Inside m b) (n : Nat) :
    (crystal m).hit b n a + (crystal m).hit a n b =
    (crystal m).hit d n c + (crystal m).hit c n d := by
  obtain ⟨f,g,hf,_,e⟩ := h
  rw [← hit_bijection hf ha hb,← hit_bijection hf hb ha]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Nat.add_comm _ _

end Synergetics.Vacancy
