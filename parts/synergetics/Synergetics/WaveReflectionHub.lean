import Synergetics.WaveReflectionBase

/-!
# Staying on one side of a mirror

Use the positive first-coordinate side or the side where
the first coordinate exceeds the second. For positive scale
and the prescribed center, `side_hub` gives an inward step
at every crystal site on the chosen strict side except the center.
The new site stays in the crystal and on that same side.

The distance budget comes from the first-neighbor case of
[StrandNagy2009], Theorem 11. It bounds both the
largest offset and half the total absolute offset. A tie
needs care here. A choice that works in the infinite grid
could land on the mirror.

References
[StrandNagy2009] Robin Strand and Benedek Nagy.
Path-Based Distance Functions in n-Dimensional Generalizations of the Face- and Body-Centered
Cubic Grids.
Discrete Applied Mathematics 157(16), 3386-3400, 2009. doi:10.1016/j.dam.2009.02.008
-/

set_option autoImplicit false
namespace Synergetics.Vacancy.Wave
open Synergetics.FCC

variable {m n d : Nat} {a b x y z X Y Z : Int}

/-- A step toward a target of magnitude at most one reduces the magnitude of a nonzero integer. -/
private theorem decrease (h : Approach x a X) (lo : -1 ≤ a) (hi : a ≤ 1) (xs : x ≠ 0) :
    X.natAbs+1 = x.natAbs := by
  unfold Approach at h
  omega

/-- Reduce both horizontal offsets when the vertical one fits the smaller budget. -/
private theorem stepXY (c : center m d a b) (hp : Inside m (x,y,z)) (pp : side d (x,y,z))
    (h : within a b (n+1) (x,y,z)) (hx : x ≠ a) (hy : y ≠ b) (hz : z.natAbs ≤ n) :
    Next m d a b n (x,y,z) := by
  obtain ⟨X,dx⟩ := approach hx
  obtain ⟨Y,dy⟩ := approach hy
  obtain ⟨px,py,pz⟩ := peak_bounds hp
  refine ⟨(X,Y,z), neighbor hp (.inl ⟨dx.one,dy.one,rfl⟩) (dx.limit px c.limits.1)
    (dy.limit py c.limits.2.1) pz ?_, ?_, ?_⟩
  · have cs := c.sep
    simp only [side] at pp
    clear hp px py pz c h hz
    by_cases e : y = 0
    · have wx := decrease dx (by omega) (by omega) (by omega)
      have wy := dy.grow
      omega
    · have wx := dx.grow
      have wy := decrease dy (by omega) (by omega) e
      omega
  · have cs := c.sep
    simp only [side,Approach] at pp dx dy ⊢
    omega
  · have u := dx.abs
    have v := dy.abs
    simp only [within] at h ⊢
    omega


/-- Use the offset comparison to preserve the strict side when moving the first coordinate alone in the
horizontal plane. -/
private theorem keepX (c : center m d a b) (pp : side d (x,y,z)) (dx : Approach x a X)
    (tie : a < x → (y-b).natAbs < (x-a).natAbs) :
    side d (X,y,Z) := by
  have cs := c.sep
  simp only [Approach,side] at dx pp ⊢
  omega

/-- Preserve the strict side when the second coordinate moves and the first stays fixed. -/
private theorem keepY (c : center m d a b) (pp : side d (x,y,z)) (dy : Approach y b Y)
    (tie : y < b → (x-a).natAbs < (y-b).natAbs ∨ a < x) :
    side d (x,Y,Z) := by
  have cs := c.sep
  simp only [Approach,side] at dy pp ⊢
  omega

/-- Move the first and third coordinates under the stated tie condition. -/
private theorem stepXZ (c : center m d a b) (hp : Inside m (x,y,z)) (pp : side d (x,y,z))
    (h : within a b (n+1) (x,y,z)) (hx : x ≠ a) (hy : (y-b).natAbs ≤ n) (hz : z ≠ 0)
    (tie : a < x → (y-b).natAbs < (x-a).natAbs) :
    Next m d a b n (x,y,z) := by
  obtain ⟨X,dx⟩ := approach hx
  obtain ⟨Z,dz⟩ := approach hz
  obtain ⟨px,py,pz⟩ := peak_bounds hp
  have v := dz.abs
  simp only [sub_zero] at v
  refine ⟨(X,y,Z), neighbor hp (.inr (.inl ⟨dx.one,rfl,dz.one⟩)) (dx.limit px c.limits.1)
    py (by omega) ?_, keepX c pp dx tie, ?_⟩
  · have wx := dx.grow
    omega
  · have u := dx.abs
    simp only [within] at h ⊢
    omega

/-- Move the second and third coordinates under the complementary side condition. -/
private theorem stepYZ (c : center m d a b) (hp : Inside m (x,y,z)) (pp : side d (x,y,z))
    (h : within a b (n+1) (x,y,z)) (hx : (x-a).natAbs ≤ n) (hy : y ≠ b) (hz : z ≠ 0)
    (tie : y < b → (x-a).natAbs < (y-b).natAbs ∨ a < x) :
    Next m d a b n (x,y,z) := by
  obtain ⟨Y,dy⟩ := approach hy
  obtain ⟨Z,dz⟩ := approach hz
  obtain ⟨px,py,pz⟩ := peak_bounds hp
  have v := dz.abs
  simp only [sub_zero] at v
  refine ⟨(x,Y,Z), neighbor hp (.inr (.inr ⟨rfl,dy.one,dz.one⟩)) px
    (dy.limit py c.limits.2.1) (by omega) ?_, keepY c pp dy tie, ?_⟩
  · have wy := dy.grow
    omega
  · have u := dy.abs
    simp only [within] at h ⊢
    omega


/-- With only the first offset nonzero, move toward its target and raise the third coordinate to one. -/
private theorem stepX (c : center m d a b) (hp : Inside m (x,b,0)) (pp : side d (x,b,0))
    (h : within a b (n+1) (x,b,0)) (hx : x ≠ a) :
    Next m d a b n (x,b,0) := by
  obtain ⟨X,dx⟩ := approach hx
  obtain ⟨px,py,_⟩ := peak_bounds hp
  -- A lone nonzero offset is even. Its magnitude is at least two, so there is room for a sideways
  -- step.
  have even := parity_offsets hp c
  simp only [within,sub_self,Int.natAbs_zero, Nat.add_zero] at h even
  have size : 2 ≤ (x-a).natAbs := by omega
  refine ⟨(X,b,1), neighbor hp (.inr (.inl ⟨dx.one,rfl,.inl rfl⟩))
    (dx.limit px c.limits.1) py c.limits.2.2.2 ?_, keepX c pp dx (by omega), ?_⟩
  · have cs := c.sep
    simp only [side,Approach] at pp dx
    omega
  · have tx := dx.abs
    simp only [within,sub_self,Int.natAbs_zero,Nat.add_zero]
    omega

/-- With only the second offset nonzero, move toward its target and raise the third coordinate to one.
-/
private theorem stepY (c : center m d a b) (hp : Inside m (a,y,0)) (pp : side d (a,y,0))
    (h : within a b (n+1) (a,y,0)) (hy : y ≠ b) :
    Next m d a b n (a,y,0) := by
  obtain ⟨Y,dy⟩ := approach hy
  obtain ⟨px,py,_⟩ := peak_bounds hp
  have even := parity_offsets hp c
  simp only [within,sub_self,Int.natAbs_zero, Nat.zero_add, Nat.add_zero] at h even
  have size : 2 ≤ (y-b).natAbs := by omega
  refine ⟨(a,Y,1), neighbor hp (.inr (.inr ⟨rfl,dy.one,.inl rfl⟩))
    px (dy.limit py c.limits.2.1) c.limits.2.2.2 ?_, keepY c pp dy (by omega), ?_⟩
  · have cs := c.sep
    have loss := decrease dy (by omega) (by omega) (by omega)
    omega
  · have ty := dy.abs
    simp only [within,sub_self,Int.natAbs_zero,Nat.zero_add]
    omega

/-- With only the last offset nonzero, reduce it while raising the first coordinate by one. -/
private theorem stepZ (c : center m d a b) (hp : Inside m (a,b,z)) (pp : side d (a,b,z))
    (h : within a b (n+1) (a,b,z)) (hz : z ≠ 0) :
    Next m d a b n (a,b,z) := by
  obtain ⟨Z,dz⟩ := approach hz
  obtain ⟨_,py,pz⟩ := peak_bounds hp
  have even := parity_offsets hp c
  simp only [within,sub_self,Int.natAbs_zero,Nat.zero_add] at h even
  have v := dz.abs
  simp only [sub_zero] at v
  refine ⟨(a+1,b,Z), neighbor hp (.inr (.inl ⟨.inl rfl,rfl,dz.one⟩))
    c.limits.2.2.1 py (by omega) (by omega), ?_, ?_⟩
  · simp only [side] at pp ⊢
    omega
  · simp only [within,sub_self,Int.natAbs_zero,Nat.add_zero]
    omega


/-- Every point of either half-crystal can reach its parity-matched hub in
at most 2m moves, entirely inside that half-crystal. -/
theorem side_hub (c : center m d a b) :
    Hub m (side d) (a,b,0) (within a b) := by
  refine ⟨covers c, ?_, ?_⟩
  · rintro ⟨x,y,z⟩ h
    simp only [within,Prod.mk.injEq] at h ⊢
    omega
  -- The zero-height cases use only the two horizontal offsets to choose the move.
  · rintro n ⟨x,y,z⟩ hp pp h
    by_cases hz : z = 0
    · subst z
      by_cases hx : x = a
      · subst x
        by_cases hy : y = b
        · subst y; exact .inl rfl
        · exact .inr (stepY c hp pp h hy)
      · by_cases hy : y = b
        · subst y; exact .inr (stepX c hp pp h hx)
        · exact .inr (stepXY c hp pp h hx hy (Nat.zero_le _))
    apply Or.inr
    by_cases atCenter : x = a ∧ y = b
    · obtain ⟨rfl,rfl⟩ := atCenter
      exact stepZ c hp pp h hz
    have bounds := h
    simp only [within] at bounds
    -- When horizontal magnitudes tie, the sign of the first offset decides which move keeps the side
    -- strict.
    by_cases chooseX : (y-b).natAbs < (x-a).natAbs ∨
        ((y-b).natAbs = (x-a).natAbs ∧ x < a)
    · exact stepXZ c hp pp h (by omega) (by omega) hz (by omega)
    · exact stepYZ c hp pp h (by omega) (by omega) hz (by omega)

end Synergetics.Vacancy.Wave

