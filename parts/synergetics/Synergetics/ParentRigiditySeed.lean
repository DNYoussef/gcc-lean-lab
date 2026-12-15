import Synergetics.ParentRigidityCore

/-!
# A three-bar attachment and the innermost FCC sites

For even scales a translated octahedron fixes the origin and four
neighbors. We fix the remaining eight neighbors in two stages by
noncoplanar three-bar attachments. The odd case starts directly with
the six vertices of the centered octahedron.
-/

set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity.Crystal
open Coxeter
open FCC (site Inside neighbors)

private theorem dot_zero {x y z v : Point} (h : triple x y z ≠ 0)
    (hx : dot3 x v = 0) (hy : dot3 y v = 0) (hz : dot3 z v = 0) : v = 0 := by
  have formula (i : Fin 3) : triple x y z * v i =
      dot3 x v * cross3 y z i + dot3 y v * cross3 z x i + dot3 z v * cross3 x y i := by
    fin_cases i
    · change triple x y z * v 0 = dot3 x v * cross3 y z 0 +
        dot3 y v * cross3 z x 0 + dot3 z v * cross3 x y 0
      simp [dot3,triple,cross3]
      ring
    · change triple x y z * v 1 = dot3 x v * cross3 y z 1 +
        dot3 y v * cross3 z x 1 + dot3 z v * cross3 x y 1
      simp [dot3,triple,cross3]
      ring
    · change triple x y z * v 2 = dot3 x v * cross3 y z 2 +
        dot3 y v * cross3 z x 2 + dot3 z v * cross3 x y 2
      simp [dot3,triple,cross3,Matrix.cons_val_two]
      ring
  funext i
  apply mul_left_cancel₀ h
  rw [formula,hx,hy,hz]
  simp

variable {m : ℕ} {u : Velocity} {p q : FCC.Point}

def Anchor (m : ℕ) (u : Velocity) (p q : FCC.Point) : Prop :=
  Inside m q ∧ Frame.quadrance p q = 2 ∧ u q = 0

theorem Flex.anchored (hu : Flex m u) (hp : Inside m p) (h : Anchor m u p q) :
    dot3 (pos p - pos q) (u p) = 0 := by
  have e := hu.bar hp h.1 h.2.1
  rw [h.2.2,sub_zero] at e
  exact e

/-- Three incident bars to stationary sites whose directions span the
ambient space force the velocity of the last vertex to vanish. -/
theorem Flex.pin (hu : Flex m u) (hp : Inside m p) (x y z : FCC.Point)
    (hx : Anchor m u p x) (hy : Anchor m u p y) (hz : Anchor m u p z)
    (det : triple (pos p - pos x) (pos p - pos y) (pos p - pos z) ≠ 0) :
    u p = 0 :=
  dot_zero det (hu.anchored hp hx) (hu.anchored hp hy) (hu.anchored hp hz)

private theorem small {a : ℤ} (ha : a*a ≤ 2) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have : a ≤ 1 := by
    by_contra h
    have : 2 ≤ a := by omega
    nlinarith
  have : -1 ≤ a := by
    by_contra h
    have : a ≤ -2 := by omega
    nlinarith
  omega

def InnerFixed (m : ℕ) (u : Velocity) : Prop :=
  ∀ p, Inside m p → Frame.radial p ≤ 2 → u p = 0

private theorem odd_inner (he : m%2 = 1) (h : Poles 0 u 0) : InnerFixed m u := by
  obtain ⟨xp,xn,yp,yn,zp,zn⟩ := h
  rintro ⟨x,y,z⟩ hp hr
  simp only [Frame.radial,Frame.inner] at hr
  have a := small (a:=x) (by nlinarith [sq_nonneg y,sq_nonneg z])
  have b := small (a:=y) (by nlinarith [sq_nonneg x,sq_nonneg z])
  have c := small (a:=z) (by nlinarith [sq_nonneg x,sq_nonneg y])
  have k := hp.2.2
  simp only [FCC.mass,he] at k
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl <;> first | assumption | (norm_num at k <;> norm_num at hr) | norm_num at hr

private theorem equator (hm : 0 < m) (he : m%2 = 0) (hu : Flex m u) (h : Poles 1 u 0)
    (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    u (0,a,b) = 0 := by
  obtain ⟨_,o,yp,yn,zp,zn⟩ := h
  have sa : u (1,a,0) = 0 := by rcases ha with rfl|rfl; exact yp; exact yn
  have sb : u (1,0,b) = 0 := by rcases hb with rfl|rfl; exact zp; exact zn
  apply hu.pin _ (0,0,0) (1,a,0) (1,0,b)
  · refine ⟨?_,?_,o⟩
    · simp [Inside,FCC.mass,FCC.peak,he]
    · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
  · refine ⟨?_,?_,sa⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · rcases hb with rfl|rfl <;> unfold Frame.quadrance <;> ring
  · refine ⟨?_,?_,sb⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · rcases ha with rfl|rfl <;> unfold Frame.quadrance <;> ring
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      norm_num [triple,pos,Lattice.embed,site,Matrix.cons_val_two]
  · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
    omega

private theorem back_y (hm : 0 < m) (he : m%2 = 0) (hu : Flex m u) (h : Poles 1 u 0)
    (a : ℤ) (ha : a = 1 ∨ a = -1) : u (-1,a,0) = 0 := by
  have e := equator hm he hu h
  apply hu.pin _ (0,0,0) (0,a,1) (0,a,-1)
  · refine ⟨?_,?_,h.2.1⟩
    · simp [Inside,FCC.mass,FCC.peak,he]
    · rcases ha with rfl|rfl <;> decide
  · refine ⟨?_,?_,e _ _ ha (.inl rfl)⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · unfold Frame.quadrance; ring
  · refine ⟨?_,?_,e _ _ ha (.inr rfl)⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · unfold Frame.quadrance; ring
  · rcases ha with rfl|rfl <;>
      norm_num [triple,pos,Lattice.embed,site,Matrix.cons_val_two]
  · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
    omega

private theorem back_z (hm : 0 < m) (he : m%2 = 0) (hu : Flex m u) (h : Poles 1 u 0)
    (b : ℤ) (hb : b = 1 ∨ b = -1) : u (-1,0,b) = 0 := by
  have e := equator hm he hu h
  apply hu.pin _ (0,0,0) (0,1,b) (0,-1,b)
  · refine ⟨?_,?_,h.2.1⟩
    · simp [Inside,FCC.mass,FCC.peak,he]
    · rcases hb with rfl|rfl <;> decide
  · refine ⟨?_,?_,e _ _ (.inl rfl) hb⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · unfold Frame.quadrance; ring
  · refine ⟨?_,?_,e _ _ (.inr rfl) hb⟩
    · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
      omega
    · unfold Frame.quadrance; ring
  · rcases hb with rfl|rfl <;>
      norm_num [triple,pos,Lattice.embed,site,Matrix.cons_val_two]
  · simp only [Inside,FCC.mass,FCC.peak,Nat.max_le]
    omega

private theorem even_inner (hm : 0 < m) (he : m%2 = 0) (hu : Flex m u) (h : Poles 1 u 0) :
    InnerFixed m u := by
  have a₁ := equator hm he hu h _ _ (.inl rfl) (.inl rfl)
  have a₂ := equator hm he hu h _ _ (.inr rfl) (.inl rfl)
  have a₃ := equator hm he hu h _ _ (.inl rfl) (.inr rfl)
  have a₄ := equator hm he hu h _ _ (.inr rfl) (.inr rfl)
  have b₁ := back_y hm he hu h _ (.inl rfl)
  have b₂ := back_y hm he hu h _ (.inr rfl)
  have c₁ := back_z hm he hu h _ (.inl rfl)
  have c₂ := back_z hm he hu h _ (.inr rfl)
  obtain ⟨_,o,yp,yn,zp,zn⟩ := h
  rintro ⟨x,y,z⟩ hp hr
  simp only [Frame.radial,Frame.inner] at hr
  have a := small (a:=x) (by nlinarith [sq_nonneg y,sq_nonneg z])
  have b := small (a:=y) (by nlinarith [sq_nonneg x,sq_nonneg z])
  have c := small (a:=z) (by nlinarith [sq_nonneg x,sq_nonneg y])
  have k := hp.2.2
  simp only [FCC.mass,he] at k
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl <;> first | assumption | (norm_num at k <;> norm_num at hr) | norm_num at hr

theorem inner_fixed (hm : 0 < m) (hu : Flex m u) (h : Poles (offset m) u 0) : InnerFixed m u := by
  unfold offset at h
  split at h
  · exact odd_inner (by assumption) h
  · exact even_inner hm (by omega) hu h

end Synergetics.Rigidity.Crystal
end
