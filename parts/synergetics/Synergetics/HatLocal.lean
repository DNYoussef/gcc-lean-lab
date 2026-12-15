import Synergetics.HatLocalGrid

/-!
# A five-kite local forcing certificate for the Hat

Fix one central Hat on the aligned grid. A packing by copies having the
same handedness leaves a gap among five specified kites. In a tiling that
gap therefore belongs to a copy of the opposite hand. The statement is
local at *every* tile. No exhaustive search over surrounding patches,
or assumption about the metatile hierarchy, is required.
-/

set_option autoImplicit false
namespace Synergetics.Hat.Aligned

/-- Cells occupied by one direct (orientation-preserving) copy. -/
def cells (a : Kite) := hat.map (a * ·)

def Packing (T : Set Kite) : Prop :=
  ∀ ⦃a b : Kite⦄, a ∈ T → b ∈ T → ∀ p, p ∈ cells a → p ∈ cells b → a = b

/-- Every placement covering a cell p has the form p*x⁻¹ for one
of the eight cells x of the standard hat. Keep precisely those
placements that do not clash with any known tile. -/
def options (known : List Kite) (p : Kite) : List Kite :=
  (hat.map fun x => p*x⁻¹).filter fun a =>
    known.all fun b => decide (a = b) || (cells b).all fun q => !(cells a).contains q

theorem Packing.in_options {T : Set Kite} (pack : Packing T) {a p : Kite}
    (ha : a ∈ T) (hp : p ∈ cells a) (known : List Kite) (hk : ∀ b ∈ known, b ∈ T) :
    a ∈ options known p := by
  apply List.mem_filter.mpr
  constructor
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

def probes : List Kite := [k 0 0 2, k 0 (-1) 1, k 0 (-1) 5, k 0 1 2, k 0 1 4]

private def a₁ := k (-1) 0 1
private def a₂ := k 0 (-1) 4
private def b₁ := k (-1) 1 5
private def b₂ := k 0 1 2

set_option maxHeartbeats 600000 in
private theorem fork : options [1] (k 0 0 2) = [b₁,a₁] := by decide

set_option maxHeartbeats 600000 in
private theorem force_a : options [1,a₁] (k 0 (-1) 1) = [a₂] := by decide

set_option maxHeartbeats 600000 in
private theorem gap_a : options [1,a₁,a₂] (k 0 (-1) 5) = [] := by decide

set_option maxHeartbeats 600000 in
private theorem force_b : options [1,b₁] (k 0 1 2) = [b₂] := by decide

set_option maxHeartbeats 600000 in
private theorem gap_b : options [1,b₁,b₂] (k 0 1 4) = [] := by decide

/-- A direct packing containing the standard hat cannot cover all five kites.
Two possible continuations at the concavity each force a placement and a gap. -/
theorem Packing.gap {T : Set Kite} (pack : Packing T) (center : 1 ∈ T) :
    ∃ p ∈ probes, ∀ a ∈ T, p ∉ cells a := by
  by_contra! cover
  have use (known : List Kite) (hk : ∀ b ∈ known, b ∈ T) (p : Kite) (hp : p ∈ probes) :
      ∃ a ∈ options known p, a ∈ T := by
    obtain ⟨a,ha,hpa⟩ := cover p hp
    exact ⟨a,pack.in_options ha hpa known hk,ha⟩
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

abbrev Tile := Bool × Kite

def footprint (t : Tile) := hat.map (place t.1 t.2)

/-- A tiling by aligned Hats, allowing both handednesses. -/
def Tiling (T : Set Tile) := ∀ p : Kite, ∃! t, t ∈ T ∧ p ∈ footprint t

def normalized (T : Set Tile) (t : Tile) : Set Kite := {a | (t.1,t.2*a) ∈ T}

theorem cell_iff (t : Tile) (a p : Kite) :
    p ∈ cells a ↔ place t.1 t.2 p ∈ footprint (t.1,t.2*a) := by
  simp only [cells,footprint,List.mem_map,place_mul,(place_injective t.1 t.2).eq_iff]

theorem Tiling.packing {T : Set Tile} (tiles : Tiling T) (t : Tile) : Packing (normalized T t) := by
  intro a b ha hb p hpa hpb
  have eq : (t.1,t.2*a) = (t.1,t.2*b) := (tiles (place t.1 t.2 p)).unique
    ⟨ha,(cell_iff t a p).mp hpa⟩ ⟨hb,(cell_iff t b p).mp hpb⟩
  exact mul_left_cancel (congrArg Prod.snd eq : t.2*a = t.2*b)

/-- Every aligned hat has at least one opposite-handed tile meeting
the five specified cells in its own coordinates. -/
theorem Tiling.opposite_near {T : Set Tile} (tiles : Tiling T) {t : Tile} (ht : t ∈ T) :
    ∃ p ∈ probes, ∃ s ∈ T, s.1 ≠ t.1 ∧ place t.1 t.2 p ∈ footprint s := by
  obtain ⟨p,hp,uncovered⟩ := (tiles.packing t).gap (by simpa [normalized] using ht)
  obtain ⟨⟨h,b⟩,⟨hs,hps⟩,_⟩ := tiles (place t.1 t.2 p)
  refine ⟨p,hp,(h,b),hs,?_,hps⟩
  intro e
  change h = t.1 at e
  subst h
  apply uncovered (t.2⁻¹*b) (by simpa [normalized] using hs)
  exact (cell_iff t _ _).mpr (by simpa using hps)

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
