import Synergetics.VacancyFCC

/-!
# Distinguishing two pairs of possible vacancies by reflection

Starting above the plane y = 0, a walk to the reflected target must
touch the plane. Counts agree on the plane and the inequality propagates
on its positive side. A zigzag remaining strictly above the plane proves
strict inequality at the first possible crossing of the crystal.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

def east (m : Nat) : FCC.Point := (2*(m:Int),m,0)
def west (m : Nat) : FCC.Point := (-2*(m:Int),m,0)
def opposite (m : Nat) : FCC.Point := (-2*(m:Int),-(m:Int),0)

theorem east_inside (m : Nat) : Inside m (east m) := by
  simp only [Inside,east,peak,mass,Nat.max_le]
  omega

theorem west_inside (m : Nat) : Inside m (west m) := by
  simp only [Inside,west,peak,mass,Nat.max_le]
  omega

theorem opposite_inside (m : Nat) : Inside m (opposite m) := by
  simp only [Inside,opposite,peak,mass,Nat.max_le]
  omega

private def mirrorY (p : FCC.Point) : FCC.Point := (p.1,-p.2.1,p.2.2)

private theorem mirror_neighbors (m : Nat) (p : FCC.Point) :
    ((neighbors m p).map mirrorY).Perm (neighbors m (mirrorY p)) := by
  have dirs : (moves.map mirrorY).Perm moves := by decide
  have perm := (dirs.map (shift (mirrorY p))).filter (fun d => decide (Inside m d))
  have same : (fun q => decide (Inside m q)) ∘ mirrorY =
      (fun q => decide (Inside m q)) := by
    funext q
    simp only [Function.comp_apply,Inside,peak,mass,mirrorY,Int.natAbs_neg]
  have e : shift (mirrorY p) ∘ mirrorY = mirrorY ∘ shift p := by
    funext q
    simp only [Function.comp_apply,shift,mirrorY,Int.neg_add]
  rw [List.map_map,e,← List.map_map,List.filter_map,same] at perm
  exact perm

private theorem mirror_hit (m t : Nat) (p : FCC.Point) :
    (crystal m).hit (opposite m) t (mirrorY p) =
    (crystal m).hit (west m) t p := by
  induction t generalizing p with
  | zero =>
    have he : mirrorY p = opposite m ↔ p = west m := by
      simp only [mirrorY,west,opposite,Prod.ext_iff]
      omega
    simp only [Graph.hit,he]
  | succ t ih =>
    rw [Graph.hit,Graph.hit,neigh_sum,neigh_sum,
      ← perm_sum ((mirror_neighbors m p).map ((crystal m).hit (opposite m) t)),List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun y _ => ih y

private theorem cross_plane {m : Nat} {p q : FCC.Point}
    (hp : 0 < p.2.1) (hq : q ∈ (crystal m).adj p) : 0 ≤ q.2.1 := by
  have h : ∀ d ∈ moves, -1 ≤ d.2.1 := by decide
  rw [crystal,List.mem_toFinset] at hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  have := h d hd
  simp only [shift]
  omega

theorem reflected_le {m : Nat} (hm : 0 < m) (t : Nat)
    {p : FCC.Point} (hp : 0 ≤ p.2.1) :
    (crystal m).hit (opposite m) t p ≤ (crystal m).hit (west m) t p := by
  induction t generalizing p with
  | zero =>
    have hne : p ≠ opposite m := by
      intro he
      rw [he] at hp
      simp only [opposite] at hp
      omega
    rw [Graph.hit, if_neg hne]
    exact Nat.zero_le _
  | succ t ih =>
    by_cases hy : p.2.1 = 0
    · have he : mirrorY p = p := by simp [Prod.ext_iff,mirrorY,hy]
      have heq := mirror_hit m (t+1) p
      rw [he] at heq
      exact Nat.le_of_eq heq
    · rw [Graph.hit,Graph.hit]
      exact Finset.sum_le_sum fun q hq => ih (cross_plane (by omega) hq)

private def zigzag (m t : Nat) : FCC.Point := (-2*(m:Int)+t,m,t%2)

private theorem zigzag_inside {m t : Nat} (ht : t ≤ 4*m) :
    Inside m (zigzag m t) := by
  simp only [Inside,zigzag,peak,mass,Nat.max_le]
  omega

private theorem zigzag_step {m t : Nat} (ht : t+1 ≤ 4*m) :
    zigzag m t ∈ (crystal m).adj (zigzag m (t+1)) := by
  rw [crystal,List.mem_toFinset]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ?_,decide_eq_true (zigzag_inside (by omega))⟩
  by_cases he : t%2 = 0
  · refine ⟨(-1,0,-1),by decide,?_⟩
    simp only [shift,zigzag,Prod.ext_iff]
    omega
  · refine ⟨(-1,0,1),by decide,?_⟩
    simp only [shift,zigzag,Prod.ext_iff]
    omega

private theorem zigzag_gap {m t : Nat} (hm : 0 < m) (ht : t ≤ 4*m) :
    (crystal m).hit (opposite m) t (zigzag m t) <
      (crystal m).hit (west m) t (zigzag m t) := by
  induction t with
  | zero =>
    have he : zigzag m 0 = west m := by simp [zigzag,west]
    have hne : west m ≠ opposite m := by
      simp only [Ne,west,opposite,Prod.mk.injEq,true_and,and_true]
      omega
    rw [he, Graph.hit, Graph.hit, if_neg hne, if_pos rfl]
    decide
  | succ t ih =>
    have hy : 0 < (zigzag m (t+1)).2.1 := by simp only [zigzag]; omega
    rw [Graph.hit,Graph.hit]
    exact Finset.sum_lt_sum (fun q hq => reflected_le hm t (cross_plane hy hq))
      ⟨zigzag m t,zigzag_step ht,ih (by omega)⟩

/-- The two west-facing destinations yield strictly different counts at
the first length at which the full east-to-west distance can be crossed. -/
theorem reflected_gap {m : Nat} (hm : 0 < m) :
    (crystal m).hit (opposite m) (4*m) (east m) <
    (crystal m).hit (west m) (4*m) (east m) := by
  have endpt : zigzag m (4*m) = east m := by
    simp only [zigzag,east,Prod.mk.injEq,true_and]
    omega
  rw [← endpt]
  exact zigzag_gap hm (Nat.le_refl _)

end Synergetics.Vacancy
