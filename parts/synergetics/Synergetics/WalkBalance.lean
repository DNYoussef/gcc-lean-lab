import Synergetics.WalkOrbits

/-! # Balancing two coordinates in an FCC cluster
We compare (x,y,z) to (x+1,y-1,z) with x ≥ y. The case x=y
needs a two-step estimate because an FCC step can skip a bisector.
-/
set_option autoImplicit false
namespace Synergetics.FCC.Balance

private def W (m t : Nat) (x y z : Int) : Int := walks m t (x,y,z)
private def G (m t : Nat) (x y z : Int) : Int :=
  W m t x y z - W m t (x+1) (y+(-1)) z

private def A (f : Int → Int → Int → Int) (x y z : Int) : Int :=
  f (x+1) (y+1) z + f (x+1) (y+(-1)) z + f (x+(-1)) (y+1) z + f (x+(-1)) (y+(-1)) z +
  f (x+1) y (z+1) + f (x+1) y (z+(-1)) + f (x+(-1)) y (z+1) + f (x+(-1)) y (z+(-1)) +
  f x (y+1) (z+1) + f x (y+1) (z+(-1)) + f x (y+(-1)) (z+1) + f x (y+(-1)) (z+(-1))

variable {m t : Nat} {x y z : Int}

private theorem step : W m (t+1) x y z =
    if Inside m (x,y,z) then A (W m t) x y z else 0 := by
  unfold W
  rw [walks]
  split <;> simp only [moves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    shift, A, Int.add_zero, Int.natCast_add, Int.ofNat_zero, Int.add_assoc]

private theorem out (h : ¬ Inside m (x,y,z)) : W m t x y z = 0 := by
  cases t <;> simp only [W,walks,if_neg h,Int.ofNat_zero]

private theorem inwards (hxy : y ≤ x)
    (h : Inside m (x+1,y+(-1),z)) : Inside m (x,y,z) := by
  simp only [Inside, peak, mass, Nat.max_le] at *
  omega

private theorem zero (hxy : y ≤ x) (hi : ¬Inside m (x,y,z)) : G m t x y z = 0 := by
  rw [G, out hi, out (fun h => hi (inwards hxy h))]
  omega

private theorem diff : A (G m t) x y z =
    A (W m t) x y z - A (W m t) (x+1) (y+(-1)) z := by
  simp only [A, G, Int.add_assoc, show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide, Int.add_zero]
  omega

private theorem rec_eq (hi : Inside m (x,y,z)) (ho : Inside m (x+1,y+(-1),z)) :
    G m (t+1) x y z = A (G m t) x y z := by
  rw [G,step,step,if_pos hi,if_pos ho,diff]

private theorem rec_le (hi : Inside m (x,y,z)) :
    A (G m t) x y z ≤ G m (t+1) x y z := by
  by_cases ho : Inside m (x+1,y+(-1),z)
  · rewrite [rec_eq hi ho]; exact Int.le_refl _
  · rw [G,step,step,if_pos hi,if_neg ho,diff]
    simp only [A,W]
    omega

private theorem mirror (m t : Nat) (a z : Int) :
    G m t (a+(-1)) (a+1) z = -G m t a a z := by
  simp only [G,W,Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide, Int.add_zero]
  rw [walks_xy m t (a+1) (a+(-1))]
  omega

private theorem eq0 {a b c : Int} (m t : Nat) (h : b = a+1) :
    G m t a b c = 0 := by
  unfold G W
  rw [walks_xy m t b a, show b+(-1)=a by omega, h]
  omega

private def Good (m t : Nat) := ∀ a b c : Int, b ≤ a → 0 ≤ G m t a b c

private theorem gen (h : Good m t) {a b c : Int} (hxy : b ≤ a+1) :
    0 ≤ G m t a b c := by
  by_cases H : b ≤ a
  · exact h a b c H
  rewrite [eq0 m t (show b = a+1 by omega)]; omega


private theorem positiveTerms (h : Good m t) (hxy : y < x) (z : Int) :
    G m t (x+1) (y+(-1)) z ≤ A (G m t) x y z := by
  unfold A
  have hg0 := gen h (a := (x+1)) (b := (y+1)) (c := z) (by omega)
  have hg2 := gen h (a := (x+(-1))) (b := (y+1)) (c := z) (by omega)
  have hg3 := gen h (a := (x+(-1))) (b := (y+(-1))) (c := z) (by omega)
  have hg4 := gen h (a := (x+1)) (b := y) (c := (z+1)) (by omega)
  have hg5 := gen h (a := (x+1)) (b := y) (c := (z+(-1))) (by omega)
  have hg6 := gen h (a := (x+(-1))) (b := y) (c := (z+1)) (by omega)
  have hg7 := gen h (a := (x+(-1))) (b := y) (c := (z+(-1))) (by omega)
  have hg8 := gen h (a := x) (b := (y+1)) (c := (z+1)) (by omega)
  have hg9 := gen h (a := x) (b := (y+1)) (c := (z+(-1))) (by omega)
  have hg10 := gen h (a := x) (b := (y+(-1))) (c := (z+1)) (by omega)
  have hg11 := gen h (a := x) (b := (y+(-1))) (c := (z+(-1))) (by omega)
  omega

private theorem g0 (h : Good m t) (hxy : y < x) (z : Int) :
    0 ≤ G m (t+1) x y z := by
  by_cases hi : Inside m (x,y,z)
  · exact Int.le_trans (h _ _ _ (by omega)) (Int.le_trans
      (positiveTerms h hxy z) (rec_le hi))
  rewrite [zero (by omega) hi]; omega


private theorem both (hm : 0 < m) (h : Inside m (x,x,z)) :
    Inside m (x+1,x+(-1),z) := by
  simp only [Inside, peak, mass, Nat.max_le] at *
  omega

private def L (m t : Nat) (a c : Int) := G m t (a+1) (a+(-1)) c
private def B (m t : Nat) (a c : Int) := G m t a a c
private def N (m t : Nat) (a c : Int) :=
  G m t (a+1) a (c+1) + G m t (a+1) a (c+(-1)) +
  G m t a (a+(-1)) (c+1) + G m t a (a+(-1)) (c+(-1))

private theorem Beq (hm : 0 < m) (hi : Inside m (x,x,z)) (t : Nat) :
    B m (t+1) x z = B m t (x+1) z + B m t (x+(-1)) z - B m t x z +
      L m t x z + N m t x z := by
  unfold B L N
  rw [rec_eq hi (both hm hi),A,mirror m t x z]
  rw [eq0 (c:= z+1) m t (show x = x+(-1)+1 by omega),
    eq0 (c:= z+(-1)) m t (show x = x+(-1)+1 by omega),
    eq0 (c:= z+1) m t (show x+1 = x+1 from rfl),
    eq0 (c:= z+(-1)) m t (show x+1 = x+1 from rfl)]
  omega

private theorem Lge (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) :
    B m t x z + G m t (x+1+1) (x+(-1)+(-1)) z + N m t x z ≤ L m (t+1) x z := by
  unfold B L N
  refine Int.le_trans ?_ (rec_le (both hm hi))
  unfold A
  have hg0 := gen h (a := (x+1+1)) (b := (x+(-1)+1)) (c := z) (by omega)
  have hg3 := gen h (a := (x+1+(-1))) (b := (x+(-1)+(-1))) (c := z) (by omega)
  have hg4 := gen h (a := (x+1+1)) (b := x+(-1)) (c := (z+1)) (by omega)
  have hg5 := gen h (a := (x+1+1)) (b := x+(-1)) (c := (z+(-1))) (by omega)
  have hg10 := gen h (a := x+1) (b := (x+(-1)+(-1))) (c := (z+1)) (by omega)
  have hg11 := gen h (a := x+1) (b := (x+(-1)+(-1))) (c := (z+(-1))) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega


private theorem gain4 (h : Good m t) (hi : Inside m ((x+1),x,(z+1))) :
    B m t x z + L m t x z + B m t (x+1) z ≤ G m (t+1) (x+1) x (z+1) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  have hg0 := gen h (a := ((x+1)+1)) (b := (x+1)) (c := (z+1)) (by omega)
  have hg1 := gen h (a := ((x+1)+1)) (b := (x+(-1))) (c := (z+1)) (by omega)
  have hg2 := gen h (a := ((x+1)+(-1))) (b := (x+1)) (c := (z+1)) (by omega)
  have hg3 := gen h (a := ((x+1)+(-1))) (b := (x+(-1))) (c := (z+1)) (by omega)
  have hg4 := gen h (a := ((x+1)+1)) (b := x) (c := ((z+1)+1)) (by omega)
  have hg5 := gen h (a := ((x+1)+1)) (b := x) (c := ((z+1)+(-1))) (by omega)
  have hg6 := gen h (a := ((x+1)+(-1))) (b := x) (c := ((z+1)+1)) (by omega)
  have hg8 := gen h (a := (x+1)) (b := (x+1)) (c := ((z+1)+1)) (by omega)
  have hg10 := gen h (a := (x+1)) (b := (x+(-1))) (c := ((z+1)+1)) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega

private theorem gain5 (h : Good m t) (hi : Inside m ((x+1),x,(z+(-1)))) :
    B m t x z + L m t x z + B m t (x+1) z ≤ G m (t+1) (x+1) x (z+(-1)) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  have hg0 := gen h (a := ((x+1)+1)) (b := (x+1)) (c := (z+(-1))) (by omega)
  have hg1 := gen h (a := ((x+1)+1)) (b := (x+(-1))) (c := (z+(-1))) (by omega)
  have hg2 := gen h (a := ((x+1)+(-1))) (b := (x+1)) (c := (z+(-1))) (by omega)
  have hg3 := gen h (a := ((x+1)+(-1))) (b := (x+(-1))) (c := (z+(-1))) (by omega)
  have hg4 := gen h (a := ((x+1)+1)) (b := x) (c := ((z+(-1))+1)) (by omega)
  have hg5 := gen h (a := ((x+1)+1)) (b := x) (c := ((z+(-1))+(-1))) (by omega)
  have hg7 := gen h (a := ((x+1)+(-1))) (b := x) (c := ((z+(-1))+(-1))) (by omega)
  have hg9 := gen h (a := (x+1)) (b := (x+1)) (c := ((z+(-1))+(-1))) (by omega)
  have hg11 := gen h (a := (x+1)) (b := (x+(-1))) (c := ((z+(-1))+(-1))) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega

private theorem gain10 (h : Good m t) (hi : Inside m (x,(x+(-1)),(z+1))) :
    B m t x z + L m t x z + B m t (x+(-1)) z ≤ G m (t+1) x (x+(-1)) (z+1) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  have hg0 := gen h (a := (x+1)) (b := ((x+(-1))+1)) (c := (z+1)) (by omega)
  have hg1 := gen h (a := (x+1)) (b := ((x+(-1))+(-1))) (c := (z+1)) (by omega)
  have hg2 := gen h (a := (x+(-1))) (b := ((x+(-1))+1)) (c := (z+1)) (by omega)
  have hg3 := gen h (a := (x+(-1))) (b := ((x+(-1))+(-1))) (c := (z+1)) (by omega)
  have hg4 := gen h (a := (x+1)) (b := (x+(-1))) (c := ((z+1)+1)) (by omega)
  have hg6 := gen h (a := (x+(-1))) (b := (x+(-1))) (c := ((z+1)+1)) (by omega)
  have hg8 := gen h (a := x) (b := ((x+(-1))+1)) (c := ((z+1)+1)) (by omega)
  have hg10 := gen h (a := x) (b := ((x+(-1))+(-1))) (c := ((z+1)+1)) (by omega)
  have hg11 := gen h (a := x) (b := ((x+(-1))+(-1))) (c := ((z+1)+(-1))) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega

private theorem gain11 (h : Good m t) (hi : Inside m (x,(x+(-1)),(z+(-1)))) :
    B m t x z + L m t x z + B m t (x+(-1)) z ≤ G m (t+1) x (x+(-1)) (z+(-1)) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  have hg0 := gen h (a := (x+1)) (b := ((x+(-1))+1)) (c := (z+(-1))) (by omega)
  have hg1 := gen h (a := (x+1)) (b := ((x+(-1))+(-1))) (c := (z+(-1))) (by omega)
  have hg2 := gen h (a := (x+(-1))) (b := ((x+(-1))+1)) (c := (z+(-1))) (by omega)
  have hg3 := gen h (a := (x+(-1))) (b := ((x+(-1))+(-1))) (c := (z+(-1))) (by omega)
  have hg5 := gen h (a := (x+1)) (b := (x+(-1))) (c := ((z+(-1))+(-1))) (by omega)
  have hg7 := gen h (a := (x+(-1))) (b := (x+(-1))) (c := ((z+(-1))+(-1))) (by omega)
  have hg9 := gen h (a := x) (b := ((x+(-1))+1)) (c := ((z+(-1))+(-1))) (by omega)
  have hg10 := gen h (a := x) (b := ((x+(-1))+(-1))) (c := ((z+(-1))+1)) (by omega)
  have hg11 := gen h (a := x) (b := ((x+(-1))+(-1))) (c := ((z+(-1))+(-1))) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega
private theorem support (hm : 0 < m) (hi : Inside m (x,x,z)) :
    (Inside m (x+1,x,z+1) ∧ Inside m (x,x+(-1),z+1)) ∨
    (Inside m (x+1,x,z+(-1)) ∧ Inside m (x,x+(-1),z+(-1))) ∨
    (Inside m (x+1,x,z+1) ∧ Inside m (x+1,x,z+(-1)) ∧
      ¬Inside m (x+(-1),x+(-1),z)) ∨
    (Inside m (x,x+(-1),z+1) ∧ Inside m (x,x+(-1),z+(-1)) ∧
      ¬Inside m (x+1,x+1,z)) := by
  simp only [Inside,peak,mass,Nat.max_le] at *
  by_cases h : z < 0
  · left; omega
  by_cases k : 0 < z
  · right; left; omega
  have hz : z = 0 := by omega
  subst z
  by_cases j : 2*x = 3*(m:Int)
  · right; right; right; omega
  by_cases l : 2*x = -3*(m:Int)
  · right; right; left; omega
  left; omega

private theorem Nge (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) (h' : Good m (t+1)) :
    B m t (x+1) z + B m t (x+(-1)) z + 2 * (B m t x z + L m t x z) ≤ N m (t+1) x z := by
  have f := h' (x+1) x (z+1) (by omega)
  have g := h' (x+1) x (z+(-1)) (by omega)
  have j := h' x (x+(-1)) (z+1) (by omega)
  have k := h' x (x+(-1)) (z+(-1)) (by omega)
  have hp : 0 ≤ B m t (x+1) z := h _ _ _ (by omega)
  have hn : 0 ≤ B m t (x+(-1)) z := h _ _ _ (by omega)
  unfold N
  rcases support hm hi with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have := gain4 h a; have := gain10 h b; omega
  · have := gain5 h a; have := gain11 h b; omega
  · have he : B m t (x+(-1)) z = 0 := zero (by omega) c
    have := gain4 h a; have := gain5 h b; omega
  · have he : B m t (x+1) z = 0 := zero (by omega) c
    have := gain10 h a; have := gain11 h b; omega

private theorem two (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) (h' : Good m (t+1)) :
    G m t (x+1+1) (x+(-1)+(-1)) z + L m t x z ≤ B m (t+2) x z := by
  have eb := Beq hm hi t
  have eb' := Beq hm hi (t+1)
  change _ ≤ B m (t+1+1) x z
  have el := Lge hm hi h
  have en := Nge hm hi h h'
  have hb : 0 ≤ B m t x z := h _ _ _ (by omega)
  have hp : 0 ≤ B m (t+1) (x+1) z := h' _ _ _ (by omega)
  have hn : 0 ≤ B m (t+1) (x+(-1)) z := h' _ _ _ (by omega)
  omega

private theorem good_zero (m : Nat) : Good m 0 := by
  intro a b c h
  by_cases hi : Inside m (a,b,c)
  · simp only [G,W,walks,if_pos hi]
    split <;> omega
  rewrite [zero h hi]; omega


private theorem good_one (hm : 0 < m) : Good m 1 := by
  intro a b c h
  have h0 := good_zero m
  by_cases eq : a = b
  · subst b
    by_cases hi : Inside m (a,a,c)
    · change 0 ≤ B m (0+1) a c
      have hb : B m 0 a c = 0 := by
        simp only [B,G,W,walks,if_pos hi,if_pos (both hm hi)]
        omega
      have f := h0 (a+1) a (c+1) (by omega)
      have g := h0 (a+1) a (c+(-1)) (by omega)
      have j := h0 a (a+(-1)) (c+1) (by omega)
      have k := h0 a (a+(-1)) (c+(-1)) (by omega)
      have hp : 0 ≤ B m 0 (a+1) c := h0 _ _ _ (by omega)
      have hn : 0 ≤ B m 0 (a+(-1)) c := h0 _ _ _ (by omega)
      have hl : 0 ≤ L m 0 a c := h0 _ _ _ (by omega)
      rw [Beq hm hi]; unfold N; omega
    rewrite [zero h hi]; omega
  exact g0 h0 (by omega) c

private theorem good (hm : 0 < m) (t : Nat) : Good m t := by
  suffices p : Good m t ∧ Good m (t+1) from p.1
  induction t with
  | zero => exact ⟨good_zero m,good_one hm⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    intro a b c h
    by_cases eq : a = b
    · subst b
      by_cases hi : Inside m (a,a,c)
      · refine Int.le_trans ?_ (two hm hi ih.1 ih.2)
        have f := ih.1 (a+1+1) (a+(-1)+(-1)) c (by omega)
        have g : 0 ≤ L m t a c := ih.1 _ _ _ (by omega)
        omega
      rewrite [zero h hi]; omega
    exact g0 ih.2 (by omega) c

theorem transfer_le (hm : 0 < m) (t : Nat) (x y z : Int) (h : y ≤ x) :
    walks m t (x+1,y-1,z) ≤ walks m t (x,y,z) := by
  have p := good hm t x y z h
  unfold G W at p
  rw [show y-1=y+(-1) by omega]
  omega

private theorem neighbour (hm : 0 < m) (hi : Inside m (x,y,z)) :
    Inside m (x+1,y+1,z) ∨ Inside m (x+1,y+(-1),z) ∨
    Inside m (x+(-1),y+1,z) ∨ Inside m (x+(-1),y+(-1),z) := by
  simp only [Inside,peak,mass,Nat.max_le] at *
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · left; omega
    right; left; omega
  by_cases hy : y < 0
  · right; right; left; omega
  right; right; right; omega

private theorem pos (hm : 0 < m) (hi : Inside m (x,y,z)) (t : Nat) :
    0 < W m t x y z := by
  induction t generalizing x y with
  | zero =>
    simp only [W,walks,if_pos hi]
    decide
  | succ t ih =>
    rw [step,if_pos hi,A]
    rcases neighbour hm hi with h|h|h|h
    all_goals have e := ih h; simp only [W] at e ⊢; omega

private theorem boundary (hm : 0 < m) (hi : Inside m (x,y,z))
    (ho : ¬Inside m (x+1,y+(-1),z)) (t : Nat) :
    0 < G m t x y z := by
  rw [G,out ho]
  have := pos hm hi t
  omega

private theorem strict (m t : Nat) (hm : 0 < m) (x y z : Int) (hxy : y ≤ x)
    (hi : Inside m (x,y,z)) (exit : 3*(m:Int) < x-y+2*(t:Int)+2) :
    0 < G m t x y z := by
  by_cases ho : Inside m (x+1,y+(-1),z)
  · cases t with
    | zero =>
      simp only [Inside,mass] at ho
      omega
    | succ t =>
      by_cases e : x=y
      · subst y
        cases t with
        | zero =>
          have hL : 0 < L m 0 x z := boundary hm ho (by
            intro h
            simp only [Inside,mass] at h
            omega) 0
          have h0 := good_zero m
          have hb : B m 0 x z = 0 := by
            simp only [B,G,W,walks,if_pos hi,if_pos ho]
            omega
          have f := h0 (x+1) x (z+1) (by omega)
          have g := h0 (x+1) x (z+(-1)) (by omega)
          have j := h0 x (x+(-1)) (z+1) (by omega)
          have k := h0 x (x+(-1)) (z+(-1)) (by omega)
          have hp : 0 ≤ B m 0 (x+1) z := h0 _ _ _ (by omega)
          have hn : 0 ≤ B m 0 (x+(-1)) z := h0 _ _ _ (by omega)
          change 0 < B m (0+1) x z
          rw [Beq hm hi]; unfold N; omega
        | succ t =>
          refine Int.lt_of_lt_of_le ?_ (two hm hi (good hm t) (good hm (t+1)))
          by_cases h2 : Inside m (x+1+1,x+(-1)+(-1),z)
          · have h4 := strict m t hm _ _ _ (by omega) h2 (by omega)
            have hL : 0 ≤ L m t x z := good hm t _ _ _ (by omega)
            omega
          · have hL : 0 < L m t x z := boundary hm ho h2 t
            have h4 := good hm t (x+1+1) (x+(-1)+(-1)) z (by omega)
            omega
      · exact Int.lt_of_lt_of_le (strict m t hm (x+1) (y+(-1)) z (by omega) ho (by omega))
          (Int.le_trans (positiveTerms (good hm t) (by omega) z) (rec_le hi))
  · exact boundary hm hi ho t
termination_by t

/-- A one-unit transfer that increases the gap between two ordered coordinates
decreases the number of allowed walks strictly at the proposed depth and later. -/
theorem transfer_strict (hm : 0 < m) (ht : depth m ≤ t)
    (hi : Inside m (x,y,z)) (hxy : y ≤ x) :
    walks m t (x+1,y-1,z) < walks m t (x,y,z) := by
  have h := strict m t hm x y z hxy hi (by unfold depth at ht; omega)
  unfold G W at h
  rw [show y-1 = y+(-1) by omega]
  omega

end Synergetics.FCC.Balance
