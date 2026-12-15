import Synergetics.WaveReflection

/-!
# Half-crystal routing

Use one hub near the origin, chosen by the parity of the FCC coset.
Reduce two nonzero offsets by one, resolving ties so that the path
remains on the required side. For a single nonzero offset, use one
spare coordinate. The radius is the maximum of the largest absolute
offset and half the sum of absolute offsets.
-/
set_option autoImplicit false

namespace Synergetics.Vacancy.Wave
open Synergetics.FCC

/-- Two kinds of strict sides for the two conjugacy classes of mirrors. -/
def side (d : Nat) (p : FCC.Point) : Prop :=
  (d = 0 ∧ 0 < p.1) ∨ (d = 1 ∧ p.2.1 < p.1)

/-- Hub coordinates (a,b,0). -/
def center (m d : Nat) (a b : Int) : Prop :=
  0 < m ∧ d ≤ 1 ∧ ((m%2 = 1 ∧ a = 1 ∧ b = 0) ∨
    (m%2 = 0 ∧ ((d = 0 ∧ a = 2 ∧ b = 0) ∨ (d = 1 ∧ a = 1 ∧ b = -1))))

def within (a b : Int) (n : Nat) (p : FCC.Point) : Prop :=
  (p.1-a).natAbs ≤ n ∧ (p.2.1-b).natAbs ≤ n ∧ p.2.2.natAbs ≤ n ∧
    (p.1-a).natAbs + (p.2.1-b).natAbs + p.2.2.natAbs ≤ 2*n

variable {m n d : Nat} {a b x y z X Y Z : Int}

theorem covers (c : center m d a b) (p : FCC.Point) (hp : Inside m p) (pp : side d p) :
    within a b (2*m) p := by
  simp only [Inside,peak,mass,side,within,Nat.max_le] at hp pp ⊢
  obtain ⟨⟨hx,hy,hz⟩,hs,_⟩ := hp
  refine ⟨?_, ?_, hz, ?_⟩
  · clear hz hs
    unfold center at c
    omega
  · clear hz hs
    unfold center at c
    omega
  · have h : a.natAbs+b.natAbs ≤ m := by clear hx hy hz hs pp; unfold center at c; omega
    have ex := Int.natAbs_sub_le p.1 a
    have ey := Int.natAbs_sub_le p.2.1 b
    clear hx hy hz c pp
    omega

def OneStep (x X : Int) : Prop := X = x+1 ∨ X = x-1

theorem intParity (x y z : Int) :
    (x.natAbs + y.natAbs + z.natAbs) % 2 = ((x+y+z)%2).toNat := by omega

theorem neighbor (hp : Inside m (x,y,z))
    (e : (OneStep x X ∧ OneStep y Y ∧ z = Z) ∨ (OneStep x X ∧ y = Y ∧ OneStep z Z) ∨
      (x = X ∧ OneStep y Y ∧ OneStep z Z))
    (peakX : X.natAbs ≤ 2*m) (peakY : Y.natAbs ≤ 2*m) (peakZ : Z.natAbs ≤ 2*m)
    (loss : X.natAbs + Y.natAbs + Z.natAbs ≤ x.natAbs + y.natAbs + z.natAbs) :
    (X,Y,Z) ∈ (crystal m).adj (x,y,z) := by
  rw [crystal,List.mem_toFinset]
  apply List.mem_filter.mpr
  constructor
  · refine List.mem_map.mpr ⟨(X-x,Y-y,Z-z),?_,by simp [shift]⟩
    unfold OneStep at e
    rcases e with ⟨(rfl|rfl),(rfl|rfl),rfl⟩|⟨(rfl|rfl),rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl),(rfl|rfl)⟩ <;>
      simp [moves]
  · apply decide_eq_true
    simp only [OneStep,Inside,mass,Nat.max_le,peak] at hp e ⊢
    refine ⟨⟨peakX,peakY,peakZ⟩,Nat.le_trans loss hp.2.1,?_⟩
    rw [← hp.2.2,intParity,intParity]
    clear hp peakX peakY peakZ loss
    omega

def Next (m d : Nat) (a b : Int) (n : Nat) (p : FCC.Point) : Prop :=
  ∃ r ∈ (crystal m).adj p, side d r ∧ within a b n r


def Approach (x a X : Int) := (x < a ∧ X = x+1) ∨ (a < x ∧ X = x-1)

theorem approach (h : x ≠ a) : ∃ X, Approach x a X := by
  rcases lt_or_gt_of_ne h with u|u
  · exact ⟨x+1,.inl ⟨u,rfl⟩⟩
  · exact ⟨x-1,.inr ⟨u,rfl⟩⟩

theorem Approach.one (h : Approach x a X) : OneStep x X := h.imp And.right And.right

theorem Approach.abs (h : Approach x a X) : (X-a).natAbs+1 = (x-a).natAbs := by
  unfold Approach at h
  omega

theorem Approach.limit (h : Approach x a X) (hx : x.natAbs ≤ 2*m) (ha : a.natAbs ≤ 2*m) :
    X.natAbs ≤ 2*m := by
  unfold Approach at h
  omega

theorem Approach.grow (h : Approach x a X) : X.natAbs ≤ x.natAbs+1 := by
  unfold Approach at h
  omega

theorem center.limits (c : center m d a b) :
    a.natAbs ≤ 2*m ∧ b.natAbs ≤ 2*m ∧ (a+1).natAbs ≤ 2*m ∧ 1 ≤ 2*m := by
  unfold center at c
  omega

theorem center.sep (c : center m d a b) : 1 ≤ a ∧ a ≤ 2 ∧ -1 ≤ b ∧ b ≤ 0 ∧
    (d = 1 → a = 1) ∧ (d = 0 → b = 0) := by
  unfold center at c
  omega

theorem peak_bounds (hp : Inside m (x,y,z)) :
    x.natAbs ≤ 2*m ∧ y.natAbs ≤ 2*m ∧ z.natAbs ≤ 2*m := by
  simpa only [peak,Nat.max_le] using hp.1

theorem parity_offsets (hp : Inside m (x,y,z)) (c : center m d a b) :
    ((x-a).natAbs+(y-b).natAbs+z.natAbs)%2 = 0 := by
  have u : (x.natAbs+y.natAbs+z.natAbs)%2=m%2 := hp.2.2
  rw [intParity] at u ⊢
  clear hp
  unfold center at c
  omega

end Synergetics.Vacancy.Wave
