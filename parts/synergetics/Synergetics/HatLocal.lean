import Synergetics.HatLocalGrid

/-!
# A five-kite local forcing certificate for the Hat

Fix one central Hat on the aligned grid. A packing by copies having the
same handedness leaves a gap among five specified kites. In a tiling that
gap therefore belongs to a copy of the opposite hand. The statement is
local at *every* tile. No exhaustive search over surrounding patches,
or assumption about the metatile hierarchy, is required.

For tilings by hats, [SmithEtAl2024] describes a cluster decomposition in
Theorem 4.1 on p. 27 and states on p. 48 that both hands occur. These pages refer
to [SmithEtAl2024a]. Here the starting point is already the aligned kite grid.

To see the local obstruction, put one Hat in standard position.
A copy of the same hand covering the first probe has just two
possible placements. Each choice forces another copy if all
five probes are to be covered. In either case one remaining
probe has no legal cover. The test `Packing.gap` works even
without a full tiling. In a tiling `Tiling.opposite_near` puts
a copy of the other hand over such a probe at every tile.

References
[SmithEtAl2024] D. Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss.
An aperiodic monotile.
Combinatorial Theory 4 (1), article 6, 2024. doi:10.5070/C64163843
[SmithEtAl2024a] D. Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss.
An aperiodic monotile. Copyedited text, arXiv:2303.10798v3.
-/

set_option autoImplicit false
namespace Synergetics.Hat.Aligned

/-- Cells occupied by one direct (orientation-preserving) copy. -/
def cells (a : Kite) := hat.map (a * ·)

/-- In a family of direct placements each kite belongs to at most one copy. -/
def Packing (T : Set Kite) : Prop :=
  ∀ ⦃a b : Kite⦄, a ∈ T → b ∈ T → ∀ p, p ∈ cells a → p ∈ cells b → a = b

/-- Every placement covering a cell p has the form p*x⁻¹ for one
of the eight cells x of the standard hat. Keep precisely those
placements that do not clash with any known tile. -/
def options (known : List Kite) (p : Kite) : List Kite :=
  (hat.map fun x => p*x⁻¹).filter fun a =>
    known.all fun b => decide (a = b) || (cells b).all fun q => !(cells a).contains q

/-- A covering copy in a packing survives every filter using known members of that packing. -/
theorem Packing.in_options {T : Set Kite} (pack : Packing T) {a p : Kite}
    (ha : a ∈ T) (hp : p ∈ cells a) (known : List Kite) (hk : ∀ b ∈ known, b ∈ T) :
    a ∈ options known p := by
  apply List.mem_filter.mpr
  constructor
  -- Recover a candidate placement by undoing the reference kite in the group.
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨x,hx,mul_inv_cancel_right a x⟩
  · apply List.all_eq_true.mpr
    intro b hb
    by_cases h : a = b
    · simp [h]
    simp only [h,decide_false,Bool.false_or]
    apply List.all_eq_true.mpr
    intro q hq
    have no : q ∉ cells a := fun hqa => h (pack ha (hk b hb) q hqa hq)
    simp [no]

/-- Five kites that cannot all be covered by one hand around the standard tile. -/
def probes : List Kite := [k 0 0 2, k 0 (-1) 1, k 0 (-1) 5, k 0 1 2, k 0 1 4]

/-- First choice leading to the two probes with second coordinate minus one. -/
private def a₁ := k (-1) 0 1
/-- Second placement forced by the lower branch. -/
private def a₂ := k 0 (-1) 4
/-- First choice leading to the two probes with second coordinate one. -/
private def b₁ := k (-1) 1 5
/-- Second placement forced by the upper branch. -/
private def b₂ := k 0 1 2

set_option maxHeartbeats 600000 in
/-- There are two possible same-hand covers of the first probe next to the central tile. -/
private theorem fork : options [1] (k 0 0 2) = [b₁,a₁] := by decide

set_option maxHeartbeats 600000 in
/-- The lower branch leaves a unique cover for the next lower probe. -/
private theorem force_a : options [1,a₁] (k 0 (-1) 1) = [a₂] := by decide

set_option maxHeartbeats 600000 in
/-- The last lower probe has no compatible cover after those placements. -/
private theorem gap_a : options [1,a₁,a₂] (k 0 (-1) 5) = [] := by decide

set_option maxHeartbeats 600000 in
/-- The upper branch leaves a unique cover for the next upper probe. -/
private theorem force_b : options [1,b₁] (k 0 1 2) = [b₂] := by decide

set_option maxHeartbeats 600000 in
/-- The last upper probe has no compatible cover after those placements. -/
private theorem gap_b : options [1,b₁,b₂] (k 0 1 4) = [] := by decide

/-- A direct packing containing the standard hat cannot cover all five kites.
In each branch, covering the next probe forces a placement that leaves the
last probe of that branch uncovered. -/
theorem Packing.gap {T : Set Kite} (pack : Packing T) (center : 1 ∈ T) :
    ∃ p ∈ probes, ∀ a ∈ T, p ∉ cells a := by
  by_contra! cover
  -- Any covering copy must occur in the finite list of compatible options.
  have use (known : List Kite) (hk : ∀ b ∈ known, b ∈ T) (p : Kite) (hp : p ∈ probes) :
      ∃ a ∈ options known p, a ∈ T := by
    obtain ⟨a,ha,hpa⟩ := cover p hp
    exact ⟨a,pack.in_options ha hpa known hk,ha⟩
  -- Split at the first probe and test only the two probes assigned to that branch.
  obtain ⟨a,m,ha⟩ := use [1] (by simpa) (k 0 0 2) (by decide)
  rw [fork] at m
  rw [List.mem_cons,List.mem_singleton] at m
  rcases m with rfl | rfl
  · obtain ⟨b,n,hb⟩ := use [1,b₁] (by simp [center,ha]) (k 0 1 2) (by decide)
    rw [force_b,List.mem_singleton] at n
    subst b
    obtain ⟨_,e,_⟩ := use [1,b₁,b₂] (by simp [center,ha,hb]) (k 0 1 4) (by decide)
    rw [gap_b] at e
    exact List.not_mem_nil e
  · obtain ⟨b,n,hb⟩ := use [1,a₁] (by simp [center,ha]) (k 0 (-1) 1) (by decide)
    rw [force_a,List.mem_singleton] at n
    subst b
    obtain ⟨_,e,_⟩ := use [1,a₁,a₂] (by simp [center,ha,hb]) (k 0 (-1) 5) (by decide)
    rw [gap_a] at e
    exact List.not_mem_nil e

/-- A handedness flag paired with a grid placement. -/
abbrev Tile := Bool × Kite

/-- The list of kites covered by a tile of the chosen hand and placement. -/
def footprint (t : Tile) := hat.map (place t.1 t.2)

/-- A tiling by aligned Hats, allowing both handednesses. -/
def Tiling (T : Set Tile) := ∀ p : Kite, ∃! t, t ∈ T ∧ p ∈ footprint t

/-- Express tiles of the chosen hand in the frame of one tile. -/
def normalized (T : Set Tile) (t : Tile) : Set Kite := {a | (t.1,t.2*a) ∈ T}

/-- A relative cell belongs to a placement exactly when its image belongs to the composed tile. -/
theorem cell_iff (t : Tile) (a p : Kite) :
    p ∈ cells a ↔ place t.1 t.2 p ∈ footprint (t.1,t.2*a) := by
  simp only [cells,footprint,List.mem_map,place_mul,(place_injective t.1 t.2).eq_iff]

/-- Unique ownership of kites gives a packing in the chosen frame. -/
theorem Tiling.packing {T : Set Tile} (tiles : Tiling T) (t : Tile) : Packing (normalized T t) := by
  intro a b ha hb p hpa hpb
  have eq : (t.1,t.2*a) = (t.1,t.2*b) := (tiles (place t.1 t.2 p)).unique
    ⟨ha,(cell_iff t a p).mp hpa⟩ ⟨hb,(cell_iff t b p).mp hpb⟩
  exact mul_left_cancel (congrArg Prod.snd eq : t.2*a = t.2*b)

/-- For every tile in an aligned tiling, an opposite-handed tile covers at
least one of the five probes in the chosen tile's frame. -/
theorem Tiling.opposite_near {T : Set Tile} (tiles : Tiling T) {t : Tile} (ht : t ∈ T) :
    ∃ p ∈ probes, ∃ s ∈ T, s.1 ≠ t.1 ∧ place t.1 t.2 p ∈ footprint s := by
  -- Take a gap in the chosen hand and ask which tile covers it in the full tiling.
  obtain ⟨p,hp,uncovered⟩ := (tiles.packing t).gap (by simpa [normalized] using ht)
  obtain ⟨⟨h,b⟩,⟨hs,hps⟩,_⟩ := tiles (place t.1 t.2 p)
  refine ⟨p,hp,(h,b),hs,?_,hps⟩
  intro e
  change h = t.1 at e
  subst h
  apply uncovered (t.2⁻¹*b) (by simpa [normalized] using hs)
  exact (cell_iff t _ _).mpr (by simpa using hps)

/-- An aligned tiling has at least one tile of each hand. -/
theorem Tiling.both_hands {T : Set Tile} (tiles : Tiling T) :
    (∃ a, (false,a) ∈ T) ∧ (∃ b, (true,b) ∈ T) := by
  obtain ⟨⟨h,a⟩,⟨ha,_⟩,_⟩ := tiles 1
  obtain ⟨_,_,⟨j,b⟩,hb,e,_⟩ := tiles.opposite_near ha
  cases h <;> cases j
  · exact False.elim (e rfl)
  · exact ⟨⟨_,ha⟩,⟨_,hb⟩⟩
  · exact ⟨⟨_,hb⟩,⟨_,ha⟩⟩
  · exact False.elim (e rfl)

end Synergetics.Hat.Aligned
