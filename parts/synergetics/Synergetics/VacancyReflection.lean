import Synergetics.VacancyFCC

/-!
# Distinguishing two pairs of possible vacancies by reflection

Starting above the plane y = 0, a walk to the reflected target must
touch the plane. Counts agree on the plane and the inequality propagates
on its positive side. A zigzag remaining strictly above the plane proves
strict inequality at the first possible crossing of the crystal.

Reflect the target across the plane where the second coordinate
vanishes. Above the plane the original target gets at least as
many walks as its reflection, with equality on the plane.
[GesselZeilberger1992], Theorem 1, uses the same fact about
crossings in its chamber argument. Here every walk must also
stay in a finite crystal.

For positive size a path with constant positive second
coordinate crosses the entire width while alternating its
third coordinate between zero and one. Along this path one
summand keeps a strict advantage at each step. At the east
endpoint this gives `reflected_gap` after a number of steps
equal to four times the size parameter.

References
[GesselZeilberger1992] Ira M. Gessel and Doron Zeilberger.
Random walk in a Weyl chamber.
Proceedings of the American Mathematical Society 115, 27-31, 1992.
doi:10.1090/S0002-9939-1992-1092920-8
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

/-- Start on the positive first-coordinate face at positive size. -/
def east (m : Nat) : FCC.Point := (2*(m:Int),m,0)
/-- The matching site on the opposite first-coordinate face. -/
def west (m : Nat) : FCC.Point := (-2*(m:Int),m,0)
/-- The reflection of the west site through the second-coordinate plane. -/
def opposite (m : Nat) : FCC.Point := (-2*(m:Int),-(m:Int),0)

/-- The east endpoint belongs to the crystal for every size. -/
theorem east_inside (m : Nat) : Inside m (east m) := by
  simp only [Inside,east,peak,mass,Nat.max_le]
  omega

/-- The west endpoint belongs to the crystal. -/
theorem west_inside (m : Nat) : Inside m (west m) := by
  simp only [Inside,west,peak,mass,Nat.max_le]
  omega

/-- The reflected endpoint also belongs to the crystal. -/
theorem opposite_inside (m : Nat) : Inside m (opposite m) := by
  simp only [Inside,opposite,peak,mass,Nat.max_le]
  omega

/-- Reverse just the second coordinate. -/
private def mirrorY (p : FCC.Point) : FCC.Point := (p.1,-p.2.1,p.2.2)

/-- Reflection permutes the neighbors onto those of the reflected point. -/
private theorem mirror_neighbors (m : Nat) (p : FCC.Point) :
    ((neighbors m p).map mirrorY).Perm (neighbors m (mirrorY p)) := by
  have dirs : (moves.map mirrorY).Perm moves := by decide
  have perm := (dirs.map (shift (mirrorY p))).filter (fun d => decide (Inside m d))
  -- Reflection preserves both the move list up to permutation and the membership test.
  have same : (fun q => decide (Inside m q)) ∘ mirrorY =
      (fun q => decide (Inside m q)) := by
    funext q
    simp only [Function.comp_apply,Inside,peak,mass,mirrorY,Int.natAbs_neg]
  have e : shift (mirrorY p) ∘ mirrorY = mirrorY ∘ shift p := by
    funext q
    simp only [Function.comp_apply,shift,mirrorY,Int.neg_add]
  rw [List.map_map,e,← List.map_map,List.filter_map,same] at perm
  exact perm

/-- Reflecting the start and target together preserves the count. -/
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

/-- One move from strictly above the plane cannot land strictly below it. -/
private theorem cross_plane {m : Nat} {p q : FCC.Point}
    (hp : 0 < p.2.1) (hq : q ∈ (crystal m).adj p) : 0 ≤ q.2.1 := by
  have h : ∀ d ∈ moves, -1 ≤ d.2.1 := by decide
  rw [crystal,List.mem_toFinset] at hq
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  have := h d hd
  simp only [shift]
  omega

/-- From the nonnegative side there are at least as many walks to the west site as to its reflection. -/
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
    -- On the plane the start is fixed by reflection. Else every neighbor stays on the same closed
    -- side.
    by_cases hy : p.2.1 = 0
    · have he : mirrorY p = p := by simp [Prod.ext_iff,mirrorY,hy]
      have heq := mirror_hit m (t+1) p
      rw [he] at heq
      exact Nat.le_of_eq heq
    · rw [Graph.hit,Graph.hit]
      exact Finset.sum_le_sum fun q hq => ih (cross_plane (by omega) hq)

/-- Advance along the first coordinate while alternating the third to preserve parity. -/
private def zigzag (m t : Nat) : FCC.Point := (-2*(m:Int)+t,m,t%2)

/-- Every zigzag site through the full width satisfies the crystal bounds. -/
private theorem zigzag_inside {m t : Nat} (ht : t ≤ 4*m) :
    Inside m (zigzag m t) := by
  simp only [Inside,zigzag,peak,mass,Nat.max_le]
  omega

/-- The preceding zigzag point is a neighbor of the next one. -/
private theorem zigzag_step {m t : Nat} (ht : t+1 ≤ 4*m) :
    zigzag m t ∈ (crystal m).adj (zigzag m (t+1)) := by
  rw [crystal,List.mem_toFinset]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ?_,decide_eq_true (zigzag_inside (by omega))⟩
  -- The parity of the index determines which way to change the third coordinate.
  by_cases he : t%2 = 0
  · refine ⟨(-1,0,-1),by decide,?_⟩
    simp only [shift,zigzag,Prod.ext_iff]
    omega
  · refine ⟨(-1,0,1),by decide,?_⟩
    simp only [shift,zigzag,Prod.ext_iff]
    omega

/-- The excess of walks to the west site stays strict along the zigzag. -/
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
    -- All neighbors give weak inequalities, and the preceding zigzag site makes one strict.
    rw [Graph.hit,Graph.hit]
    exact Finset.sum_lt_sum (fun q hq => reflected_le hm t (cross_plane hy hq))
      ⟨zigzag m t,zigzag_step ht,ih (by omega)⟩

/-- The two west-facing destinations yield strictly different counts at
the first length at which the full east-to-west distance can be crossed. -/
theorem reflected_gap {m : Nat} (hm : 0 < m) :
    (crystal m).hit (opposite m) (4*m) (east m) <
    (crystal m).hit (west m) (4*m) (east m) := by
  -- Crossing the full width brings the first coordinate to the east face.
  -- The even number of steps returns the third coordinate to zero.
  have endpt : zigzag m (4*m) = east m := by
    simp only [zigzag,east,Prod.mk.injEq,true_and]
    omega
  rw [← endpt]
  exact zigzag_gap hm (Nat.le_refl _)

end Synergetics.Vacancy
