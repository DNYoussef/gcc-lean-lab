import Synergetics.VacancyPair

/-!
# Isomorphism of graphs with two vacancies

The test uses no labels on surviving vertices. An isomorphism is a
bijection of surviving vertex sets preserving and reflecting adjacency.
-/

set_option autoImplicit false
namespace Synergetics.Vacancy.Graph

open Finset

variable {α : Type} [DecidableEq α] (G : Graph α)

/-- Surviving members of an arbitrary vertex set. -/
def afterPair (s : Finset α) (a b : α) : Finset α :=
  s.filter fun x => ¬ (x = a ∨ x = b)

/-- Isomorphism of the two induced subgraphs after deleting {a,b} and {c,d}. -/
def PairCardsIso (a b c d : α) : Prop :=
  ∃ f : α → α, Set.BijOn f ↑(afterPair G.sites a b) ↑(afterPair G.sites c d) ∧
    ∀ x ∈ afterPair G.sites a b, ∀ y ∈ afterPair G.sites a b,
      (y ∈ G.adj x ↔ f y ∈ G.adj (f x))

private theorem survive_sum (s : Finset α) (a b : α) (t : Nat) :
    ∑ x ∈ afterPair s a b, G.pairAvoid a b t x = ∑ x ∈ s, G.pairAvoid a b t x := by
  apply sum_subset (filter_subset _ _)
  intro x hx dead
  have e : x = a ∨ x = b := by
    by_contra hn
    exact dead (mem_filter.mpr ⟨hx,hn⟩)
  cases t <;> rw [pairAvoid,if_pos e]

private theorem survives_edge {a b x y : α} (hx : x ∈ afterPair G.sites a b)
    (hy : y ∈ afterPair (G.adj x) a b) : y ∈ afterPair G.sites a b :=
  mem_filter.mpr ⟨G.closed (mem_filter.mp hx).1 (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩

/-- Isomorphic two-vacancy subgraphs have identical totals at every round. -/
theorem pair_card_totals {a b c d : α} (h : G.PairCardsIso a b c d) (n : Nat) :
    G.pairRemaining a b n = G.pairRemaining c d n := by
  obtain ⟨f,⟨maps,inj,surj⟩,edges⟩ := h
  have localEq (t : Nat) (x : α) (hx : x ∈ afterPair G.sites a b) :
      G.pairAvoid a b t x = G.pairAvoid c d t (f x) := by
    have fx : f x ∈ afterPair G.sites c d := maps hx
    induction t generalizing x with
    | zero =>
      simp only [pairAvoid,if_neg (mem_filter.mp hx).2,if_neg (mem_filter.mp fx).2]
    | succ t ih =>
      rw [pairAvoid,pairAvoid,if_neg (mem_filter.mp hx).2,if_neg (mem_filter.mp fx).2,
        ← G.survive_sum,← G.survive_sum (G.adj (f x)) c d]
      refine sum_bij (fun y _ => f y) ?_ ?_ ?_ ?_
      · intro y hy
        have live := G.survives_edge hx hy
        exact mem_filter.mpr ⟨(edges x hx y live).mp (mem_filter.mp hy).1,
          (mem_filter.mp (maps live)).2⟩
      · intro y hy z hz e
        exact inj (G.survives_edge hx hy) (G.survives_edge hx hz) e
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := surj (G.survives_edge fx hz)
        exact ⟨y,mem_filter.mpr ⟨(edges x hx y hy).mpr (mem_filter.mp hz).1,
          (mem_filter.mp hy).2⟩,rfl⟩
      · intro y hy
        have live := G.survives_edge hx hy
        exact ih _ live (maps live)
  unfold pairRemaining
  rw [← G.survive_sum,← G.survive_sum G.sites c d]
  refine sum_bij (fun x _ => f x) (fun _ hx => maps hx)
    (fun _ hx _ hy e => inj hx hy e) ?_ (localEq n)
  intro y hy
  obtain ⟨x,hx,e⟩ := surj hy
  exact ⟨x,hx,e⟩

end Synergetics.Vacancy.Graph
