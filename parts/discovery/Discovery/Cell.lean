import GKResearchLab.EntropyMixing

/-! Local energy and a sharp radius inequality on the gasket.
A translated boundary is a bookkeeping device for the harmonic extension.
Its cost changes only by the difference of the boundary energies. -/
noncomputable section
namespace Discovery.Gasket
open GK.Gasket GK.EntropyMixing

def inside : ℕ → Cell → Vertex → Prop
  | 0, w, v => v = (vertices w).a ∨ v = (vertices w).b ∨ v = (vertices w).c
  | n+1, w, v => inside n w.first v ∨ inside n w.second v ∨ inside n w.third v

theorem corners (n : ℕ) (w : Cell) :
    inside n w (vertices w).a ∧ inside n w (vertices w).b ∧ inside n w (vertices w).c := by
  induction n generalizing w with
  | zero => simp [inside]
  | succ n ih =>
    simp only [inside]
    exact ⟨.inl (ih w.first).1,.inr (.inl (ih w.second).2.1),.inr (.inr (ih w.third).2.2)⟩

theorem lift_inside {n : ℕ} {w : Cell} {v : Vertex} (h : inside n w v) :
    inside (n+depth w) .root v := by
  induction w generalizing n with
  | root => exact h
  | first w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inl h)
  | second w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inr (.inl h))
  | third w ih =>
    rw [depth,show n+(depth w+1) = (n+1)+depth w by omega]
    exact ih (by rw [inside]; exact .inr (.inr h))

theorem root_cover {n : ℕ} {v : Vertex} (h : birth v ≤ n) : inside n .root v := by
  cases v with
  | outer i =>
    cases i
    · exact (corners n .root).1
    · exact (corners n .root).2.1
    · exact (corners n .root).2.2
  | junction w i =>
    change depth w + 1 ≤ n at h
    let k := n - (depth w+1)
    have en : n = k+1+depth w := by unfold k; omega
    rw [en]
    apply lift_inside
    rw [inside]
    cases i
    · exact .inr (.inl (corners k w.second).2.2)
    · exact .inl (corners k w.first).2.2
    · exact .inl (corners k w.first).2.1

def cost (u : Data) (n : ℕ) (w : Cell) : ℝ :=
  (5/3:ℝ)^n * levelSum (fun k => energy (boundary u k)) n w

theorem cost_next (u : Data) (n : ℕ) (w : Cell) :
    cost u (n+1) w = (5/3:ℝ)*(cost u n w.first + cost u n w.second + cost u n w.third) := by
  simp only [cost,levelSum,pow_succ]
  ring

theorem cost_ge (u : Data) (n : ℕ) (w : Cell) : energy (boundary u w) ≤ cost u n w := by
  induction n generalizing w with
  | zero => simp [cost,levelSum]
  | succ n ih =>
    rw [cost_next]
    have h : (3/5:ℝ)*energy (boundary u w) ≤ energy (boundary u w.first) +
        energy (boundary u w.second) + energy (boundary u w.third) := by
      change _ ≤ refined (boundary u w) (mid u w)
      rw [decomposition]
      exact le_add_of_nonneg_right (defect_nonneg _ _)
    linarith only [h,ih w.first,ih w.second,ih w.third]

theorem cost_pos (u : Data) (n : ℕ) (w : Cell) : 0 ≤ cost u n w :=
  (GK.Gasket.energy_nonneg _).trans (cost_ge u n w)

def plus (x d : Values) : Values := ⟨x.a+d.a,x.b+d.b,x.c+d.c⟩
def total (x : Values) : ℝ := x.a+x.b+x.c
def shiftCost (u : Data) (n : ℕ) (w : Cell) (d : Values) : ℝ :=
  cost u n w - energy (boundary u w) + energy (plus (boundary u w) d)

def left (d : Values) : Values := ⟨d.a,(harmonic d).c,(harmonic d).b⟩
def middle (d : Values) : Values := ⟨(harmonic d).c,d.b,(harmonic d).a⟩
def right (d : Values) : Values := ⟨(harmonic d).b,(harmonic d).a,d.c⟩

theorem shift_ge (u : Data) (n : ℕ) (w : Cell) (d : Values) :
    energy (plus (boundary u w) d) ≤ shiftCost u n w d :=
  le_add_of_nonneg_left (sub_nonneg.mpr (cost_ge u n w))

private theorem add_defect (x y d : Values) :
    defect (plus x d) (plus y (harmonic d)) = defect x y := by
  have eq : diff (plus y (harmonic d)) (harmonic (plus x d)) = diff y (harmonic x) := by
    ext <;> simp only [diff,plus,harmonic] <;> ring
  unfold defect
  rw [eq]

set_option maxHeartbeats 800000 in
theorem shift_next (u : Data) (n : ℕ) (w : Cell) (d : Values) :
    shiftCost u (n+1) w d = (5/3:ℝ)*(shiftCost u n w.first (left d) +
      shiftCost u n w.second (middle d) + shiftCost u n w.third (right d)) := by
  have dec : energy (boundary u w.first) + energy (boundary u w.second) +
      energy (boundary u w.third) = (3/5:ℝ)*energy (boundary u w) +
        defect (boundary u w) (mid u w) := decomposition (boundary u w) (mid u w)
  have shifted : energy (plus (boundary u w.first) (left d)) +
      energy (plus (boundary u w.second) (middle d)) +
      energy (plus (boundary u w.third) (right d)) =
      (3/5:ℝ)*energy (plus (boundary u w) d) + defect (boundary u w) (mid u w) := by
    change refined (plus (boundary u w) d) (plus (mid u w) (harmonic d)) = _
    rw [decomposition,add_defect]
  unfold shiftCost
  rw [cost_next]
  linarith only [dec,shifted]

/-- Any side can be bounded against the three-edge energy. -/
theorem side (x : Values) (t : ℝ) :
    2*t*(x.a-x.b) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 ∧
    2*t*(x.a-x.c) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 ∧
    2*t*(x.b-x.c) ≤ (5/3:ℝ)*energy x + (2/5:ℝ)*t^2 := by
  unfold energy
  refine ⟨?_,?_,?_⟩
  · linarith only [sq_nonneg (5*(x.a-x.b)-2*t),sq_nonneg (x.a+x.b-2*x.c)]
  · linarith only [sq_nonneg (5*(x.a-x.c)-2*t),sq_nonneg (x.a+x.c-2*x.b)]
  · linarith only [sq_nonneg (5*(x.b-x.c)-2*t),sq_nonneg (x.b+x.c-2*x.a)]

/-- All three shifted corner values have the sign required by the dual test. -/
def Compatible (t : ℝ) (d : Values) := 0 ≤ t*d.a ∧ 0 ≤ t*d.b ∧ 0 ≤ t*d.c

private theorem propagate {d : Values} {t : ℝ} (h : Compatible t d) :
    Compatible (3*t/5) (left d) ∧ Compatible (3*t/5) (middle d) ∧
      Compatible (3*t/5) (right d) := by
  obtain ⟨a,b,c⟩ := h
  simp only [Compatible,left,middle,right,harmonic]
  repeat' apply And.intro
  all_goals linarith only [a,b,c]

set_option maxHeartbeats 800000 in
/-- Dual radius estimate after any compatible harmonic boundary shift. -/
theorem radius (u : Data) {n : ℕ} {w : Cell} {v : Vertex} (hv : inside n w v)
    {t : ℝ} {d : Values} (hd : Compatible t d) :
    2*t*(3*u v-total (plus (boundary u w) d)) ≤ shiftCost u n w d + 2*t^2 := by
  induction n generalizing w d t with
  | zero =>
    have eq : shiftCost u 0 w d = energy (plus (boundary u w) d) := by
      simp [shiftCost,cost,levelSum]
    rw [eq]
    let x := plus (boundary u w) d
    have sum : ∀ r s q : ℝ, 2*t*(2*r-s-q) ≤
        (r-s)^2+(s-q)^2+(q-r)^2+2*t^2 := by
      intro r s q
      linarith only [sq_nonneg (r-s-t),sq_nonneg (r-q-t),sq_nonneg (s-q)]
    have a := sum x.a x.b x.c
    have b := sum x.b x.c x.a
    have c := sum x.c x.a x.b
    obtain ⟨pa,pb,pc⟩ := hd
    simp only [energy,total]
    simp only [x,plus,boundary] at a b c ⊢
    rw [inside] at hv
    rcases hv with rfl|rfl|rfl <;> linarith only [a,b,c,pa,pb,pc]
  | succ n ih =>
    obtain ⟨hA,hB,hC⟩ := propagate hd
    let A := plus (boundary u w.first) (left d)
    let B := plus (boundary u w.second) (middle d)
    let C := plus (boundary u w.third) (right d)
    have eA := shift_ge u n w.first (left d)
    have eB := shift_ge u n w.second (middle d)
    have eC := shift_ge u n w.third (right d)
    rw [shift_next]
    rw [inside] at hv
    rcases hv with h|h|h
    · have diff : total A-total (plus (boundary u w) d) = B.a-B.b+(C.a-C.c) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hA
      change 2*(3*t/5)*(3*u v-total A) ≤ _ at k
      change energy B ≤ _ at eB
      change energy C ≤ _ at eC
      linarith only [k,(side B t).1,(side C t).2.1,eB,eC,congrArg (fun z => t*z) diff]
    · have diff : total B-total (plus (boundary u w) d) = A.b-A.a+(C.b-C.c) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hB
      change 2*(3*t/5)*(3*u v-total B) ≤ _ at k
      change energy A ≤ _ at eA
      change energy C ≤ _ at eC
      linarith only [k,(side A (-t)).1,(side C t).2.2,eA,eC,congrArg (fun z => t*z) diff]
    · have diff : total C-total (plus (boundary u w) d) = A.c-A.a+(B.c-B.b) := by
        simp only [A,B,C,total,plus,boundary_first,boundary_second,boundary_third,left,middle,right]
        ring
      have k := ih h hC
      change 2*(3*t/5)*(3*u v-total C) ≤ _ at k
      change energy A ≤ _ at eA
      change energy B ≤ _ at eB
      linarith only [k,(side A (-t)).2.1,(side B (-t)).2.2,eA,eB,congrArg (fun z => t*z) diff]
end Discovery.Gasket
