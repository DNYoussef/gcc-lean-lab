import Synergetics.WalkOrbits

/-! # Balancing two coordinates in an FCC cluster
We compare (x,y,z) to (x+1,y-1,z) with x ≥ y. The case x=y
needs a two-step estimate because an FCC step can skip a bisector.

Moving one unit from the smaller coordinate to the larger increases
their difference by two. The first question is whether that move
can increase a walk count. For positive scale `transfer_le` rules
this out at every length, even with signed coordinates.

The twelve moves in [Koutschan2013], p. 3, (1), include a step
that jumps from equal coordinates to the other side of the
comparison. Swapping coordinates shows that this step contributes
the negative of the old difference in `Beq`. The lower bound in
`two` combines two rounds to compensate for that negative term.
With a start inside the cluster, `transfer_strict` obtains a strict
loss from the prescribed depth onward.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.Balance

/-- The number of walks cast to integers so differences can be signed. -/
private def W (m t : Nat) (x y z : Int) : Int := walks m t (x,y,z)
/-- The count here minus the count after increasing x and decreasing y by one. -/
private def G (m t : Nat) (x y z : Int) : Int :=
  W m t x y z - W m t (x+1) (y+(-1)) z

/-- Sum an integer-valued function at all twelve adjacent lattice points. -/
private def A (f : Int → Int → Int → Int) (x y z : Int) : Int :=
  f (x+1) (y+1) z + f (x+1) (y+(-1)) z + f (x+(-1)) (y+1) z + f (x+(-1)) (y+(-1)) z +
  f (x+1) y (z+1) + f (x+1) y (z+(-1)) + f (x+(-1)) y (z+1) + f (x+(-1)) y (z+(-1)) +
  f x (y+1) (z+1) + f x (y+1) (z+(-1)) + f x (y+(-1)) (z+1) + f x (y+(-1)) (z+(-1))

variable {m t : Nat} {x y z : Int}

/-- The integer count sums over all directions inside and vanishes at outside starts. -/
private theorem step : W m (t+1) x y z =
    if Inside m (x,y,z) then A (W m t) x y z else 0 := by
  unfold W
  rw [walks]
  split <;> simp only [moves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    shift, A, Int.add_zero, Int.natCast_add, Int.ofNat_zero, Int.add_assoc]

/-- An outside start contributes zero at every length. -/
private theorem out (h : ¬ Inside m (x,y,z)) : W m t x y z = 0 := by
  cases t <;> simp only [W,walks,if_neg h,Int.ofNat_zero]

/-- If the point with a wider coordinate gap is inside, so is the original ordered point. -/
private theorem inwards (hxy : y ≤ x)
    (h : Inside m (x+1,y+(-1),z)) : Inside m (x,y,z) := by
  simp only [Inside, peak, mass, Nat.max_le] at *
  omega

/-- A starting point outside with ordered coordinates has zero comparison difference. -/
private theorem zero (hxy : y ≤ x) (hi : ¬Inside m (x,y,z)) : G m t x y z = 0 := by
  rw [G, out hi, out (fun h => hi (inwards hxy h))]
  omega

/-- Taking the directed difference commutes with summing over moves. -/
private theorem diff : A (G m t) x y z =
    A (W m t) x y z - A (W m t) (x+1) (y+(-1)) z := by
  simp only [A, G, Int.add_assoc, show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide, Int.add_zero]
  omega

/-- With both starting points inside, the next difference equals the sum of neighboring differences. -/
private theorem rec_eq (hi : Inside m (x,y,z)) (ho : Inside m (x+1,y+(-1),z)) :
    G m (t+1) x y z = A (G m t) x y z := by
  rw [G,step,step,if_pos hi,if_pos ho,diff]

/-- With only the first start known to be inside, the neighboring sum is a lower bound. -/
private theorem rec_le (hi : Inside m (x,y,z)) :
    A (G m t) x y z ≤ G m (t+1) x y z := by
  by_cases ho : Inside m (x+1,y+(-1),z)
  · rewrite [rec_eq hi ho]; exact Int.le_refl _
  -- When the second start is outside its recurrence replaces a nonnegative sum by zero.
  · rw [G,step,step,if_pos hi,if_neg ho,diff]
    simp only [A,W]
    omega

/-- Reflecting across the diagonal changes the sign of the comparison based at equality. -/
private theorem mirror (m t : Nat) (a z : Int) :
    G m t (a+(-1)) (a+1) z = -G m t a a z := by
  simp only [G,W,Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide, Int.add_zero]
  rw [walks_xy m t (a+1) (a+(-1))]
  omega

/-- When the second coordinate exceeds the first by one, the transfer merely exchanges them. -/
private theorem eq0 {a b c : Int} (m t : Nat) (h : b = a+1) :
    G m t a b c = 0 := by
  unfold G W
  rw [walks_xy m t b a, show b+(-1)=a by omega, h]
  omega

/-- All differences at ordered pairs of coordinates are nonnegative at this time. -/
private def Good (m t : Nat) := ∀ a b c : Int, b ≤ a → 0 ≤ G m t a b c

/-- The zero difference at exchanged coordinates extends the bound one unit across equality. -/
private theorem gen (h : Good m t) {a b c : Int} (hxy : b ≤ a+1) :
    0 ≤ G m t a b c := by
  by_cases H : b ≤ a
  · exact h a b c H
  rewrite [eq0 m t (show b = a+1 by omega)]; omega


/-- Off the diagonal the sum dominates its term in the direction widening the gap. -/
private theorem positiveTerms (h : Good m t) (hxy : y < x) (z : Int) :
    G m t (x+1) (y+(-1)) z ≤ A (G m t) x y z := by
  unfold A
  -- Check the other eleven differences, including the possible exchange case.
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

/-- At a strictly ordered pair the next comparison is nonnegative. -/
private theorem g0 (h : Good m t) (hxy : y < x) (z : Int) :
    0 ≤ G m (t+1) x y z := by
  by_cases hi : Inside m (x,y,z)
  · exact Int.le_trans (h _ _ _ (by omega)) (Int.le_trans
      (positiveTerms h hxy z) (rec_le hi))
  rewrite [zero (by omega) hi]; omega


/-- At a diagonal site in a positive cluster the first outward comparison site still lies inside. -/
private theorem both (hm : 0 < m) (h : Inside m (x,x,z)) :
    Inside m (x+1,x+(-1),z) := by
  simp only [Inside, peak, mass, Nat.max_le] at *
  omega

/-- The comparison difference one transfer away from the diagonal. -/
private def L (m t : Nat) (a c : Int) := G m t (a+1) (a+(-1)) c
/-- The comparison difference at two equal coordinates. -/
private def B (m t : Nat) (a c : Int) := G m t a a c
/-- Sum the four adjacent comparisons with first-coordinate gap one and a changed third coordinate. -/
private def N (m t : Nat) (a c : Int) :=
  G m t (a+1) a (c+1) + G m t (a+1) a (c+(-1)) +
  G m t a (a+(-1)) (c+1) + G m t a (a+(-1)) (c+(-1))

/-- At equality the next difference contains the previous one with a negative sign. -/
private theorem Beq (hm : 0 < m) (hi : Inside m (x,x,z)) (t : Nat) :
    B m (t+1) x z = B m t (x+1) z + B m t (x+(-1)) z - B m t x z +
      L m t x z + N m t x z := by
  unfold B L N
  -- The reflected step subtracts the diagonal term.
  rw [rec_eq hi (both hm hi),A,mirror m t x z]
  -- Four other terms vanish because their two starts are coordinate exchanges.
  rw [eq0 (c:= z+1) m t (show x = x+(-1)+1 by omega),
    eq0 (c:= z+(-1)) m t (show x = x+(-1)+1 by omega),
    eq0 (c:= z+1) m t (show x+1 = x+1 from rfl),
    eq0 (c:= z+(-1)) m t (show x+1 = x+1 from rfl)]
  omega

/-- The next comparison one transfer out dominates the diagonal, the next outward difference and the
four cross terms. -/
private theorem Lge (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) :
    B m t x z + G m t (x+1+1) (x+(-1)+(-1)) z + N m t x z ≤ L m (t+1) x z := by
  unfold B L N
  refine Int.le_trans ?_ (rec_le (both hm hi))
  unfold A
  -- Discard the other six terms using their nonnegativity.
  have hg0 := gen h (a := (x+1+1)) (b := (x+(-1)+1)) (c := z) (by omega)
  have hg3 := gen h (a := (x+1+(-1))) (b := (x+(-1)+(-1))) (c := z) (by omega)
  have hg4 := gen h (a := (x+1+1)) (b := x+(-1)) (c := (z+1)) (by omega)
  have hg5 := gen h (a := (x+1+1)) (b := x+(-1)) (c := (z+(-1))) (by omega)
  have hg10 := gen h (a := x+1) (b := (x+(-1)+(-1))) (c := (z+1)) (by omega)
  have hg11 := gen h (a := x+1) (b := (x+(-1)+(-1))) (c := (z+(-1))) (by omega)
  simp only [Int.add_assoc,show (1:Int)+(-1)=0 by decide,
    show (-1:Int)+1=0 by decide,Int.add_zero] at *
  omega


/-- The neighbor increasing the first and third coordinates controls three differences after one step.
-/
private theorem gain4 (h : Good m t) (hi : Inside m ((x+1),x,(z+1))) :
    B m t x z + L m t x z + B m t (x+1) z ≤ G m (t+1) (x+1) x (z+1) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  -- Keep three of the terms returning to the original third coordinate.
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

/-- Decreasing the third coordinate instead gives the same three lower bounds on the first-coordinate
side. -/
private theorem gain5 (h : Good m t) (hi : Inside m ((x+1),x,(z+(-1)))) :
    B m t x z + L m t x z + B m t (x+1) z ≤ G m (t+1) (x+1) x (z+(-1)) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  -- Three selected terms at the original third coordinate supply two diagonal values and one outward
  -- value.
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

/-- The neighbor decreasing the second coordinate and raising the third controls the lower diagonal and
two nearby terms. -/
private theorem gain10 (h : Good m t) (hi : Inside m (x,(x+(-1)),(z+1))) :
    B m t x z + L m t x z + B m t (x+(-1)) z ≤ G m (t+1) x (x+(-1)) (z+1) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  -- Select three returning steps on the lower side of the diagonal.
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

/-- Decreasing both the second and third coordinates gives the same lower bound with the lower diagonal.
-/
private theorem gain11 (h : Good m t) (hi : Inside m (x,(x+(-1)),(z+(-1)))) :
    B m t x z + L m t x z + B m t (x+(-1)) z ≤ G m (t+1) x (x+(-1)) (z+(-1)) := by
  unfold B L
  refine Int.le_trans ?_ (rec_le hi)
  unfold A
  -- The remaining directions satisfy the nonnegative comparison or the exchange case.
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
/-- Every diagonal start supplies a usable pair of side neighbors, with any missing diagonal
contribution outside. -/
private theorem support (hm : 0 < m) (hi : Inside m (x,x,z)) :
    (Inside m (x+1,x,z+1) ∧ Inside m (x,x+(-1),z+1)) ∨
    (Inside m (x+1,x,z+(-1)) ∧ Inside m (x,x+(-1),z+(-1))) ∨
    (Inside m (x+1,x,z+1) ∧ Inside m (x+1,x,z+(-1)) ∧
      ¬Inside m (x+(-1),x+(-1),z)) ∨
    (Inside m (x,x+(-1),z+1) ∧ Inside m (x,x+(-1),z+(-1)) ∧
      ¬Inside m (x+1,x+1,z)) := by
  simp only [Inside,peak,mass,Nat.max_le] at *
  -- When the third coordinate is nonzero choose steps toward zero.
  by_cases h : z < 0
  · left; omega
  by_cases k : 0 < z
  · right; left; omega
  have hz : z = 0 := by omega
  subst z
  -- At zero distinguish the two extreme diagonal positions from the interior.
  by_cases j : 2*x = 3*(m:Int)
  · right; right; right; omega
  by_cases l : 2*x = -3*(m:Int)
  · right; right; left; omega
  left; omega

/-- At the next round the four side terms together cover the diagonal neighbors and twice the central
and outward terms. -/
private theorem Nge (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) (h' : Good m (t+1)) :
    B m t (x+1) z + B m t (x+(-1)) z + 2 * (B m t x z + L m t x z) ≤ N m (t+1) x z := by
  have f := h' (x+1) x (z+1) (by omega)
  have g := h' (x+1) x (z+(-1)) (by omega)
  have j := h' x (x+(-1)) (z+1) (by omega)
  have k := h' x (x+(-1)) (z+(-1)) (by omega)
  have hp : 0 ≤ B m t (x+1) z := h _ _ _ (by omega)
  have hn : 0 ≤ B m t (x+(-1)) z := h _ _ _ (by omega)
  unfold N
  -- Use two available neighbors. In the one-sided cases the missing diagonal contributes zero.
  rcases support hm hi with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have := gain4 h a; have := gain10 h b; omega
  · have := gain5 h a; have := gain11 h b; omega
  · have he : B m t (x+(-1)) z = 0 := zero (by omega) c
    have := gain4 h a; have := gain5 h b; omega
  · have he : B m t (x+1) z = 0 := zero (by omega) c
    have := gain10 h a; have := gain11 h b; omega

/-- Two rounds at equality dominate the previous comparisons one and two transfers out. -/
private theorem two (hm : 0 < m) (hi : Inside m (x,x,z)) (h : Good m t) (h' : Good m (t+1)) :
    G m t (x+1+1) (x+(-1)+(-1)) z + L m t x z ≤ B m (t+2) x z := by
  -- Write the diagonal recurrence at two successive times.
  have eb := Beq hm hi t
  have eb' := Beq hm hi (t+1)
  change _ ≤ B m (t+1+1) x z
  -- Lower bounds on the outward and side sums compensate for the subtracted term.
  have el := Lge hm hi h
  have en := Nge hm hi h h'
  have hb : 0 ≤ B m t x z := h _ _ _ (by omega)
  have hp : 0 ≤ B m (t+1) (x+1) z := h' _ _ _ (by omega)
  have hn : 0 ≤ B m (t+1) (x+(-1)) z := h' _ _ _ (by omega)
  omega

/-- At length zero membership is monotone under the inward comparison. -/
private theorem good_zero (m : Nat) : Good m 0 := by
  intro a b c h
  by_cases hi : Inside m (a,b,c)
  · simp only [G,W,walks,if_pos hi]
    split <;> omega
  rewrite [zero h hi]; omega


/-- All ordered pairs give nonnegative differences after the first step at positive scale. -/
private theorem good_one (hm : 0 < m) : Good m 1 := by
  intro a b c h
  have h0 := good_zero m
  by_cases eq : a = b
  · subst b
    by_cases hi : Inside m (a,a,c)
    · change 0 ≤ B m (0+1) a c
      -- Both initial sites on this comparison are inside, so the negative term starts at zero.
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

/-- Simultaneously preserve nonnegativity at two successive lengths. -/
private theorem good (hm : 0 < m) (t : Nat) : Good m t := by
  suffices p : Good m t ∧ Good m (t+1) from p.1
  induction t with
  | zero => exact ⟨good_zero m,good_one hm⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    intro a b c h
    -- Use the two-round estimate only at equality. A single step suffices off the diagonal.
    by_cases eq : a = b
    · subst b
      by_cases hi : Inside m (a,a,c)
      · refine Int.le_trans ?_ (two hm hi ih.1 ih.2)
        have f := ih.1 (a+1+1) (a+(-1)+(-1)) c (by omega)
        have g : 0 ≤ L m t a c := ih.1 _ _ _ (by omega)
        omega
      rewrite [zero h hi]; omega
    exact g0 ih.2 (by omega) c

/-- At positive scale, widening an ordered coordinate pair by a unit transfer cannot increase its walk
count. -/
theorem transfer_le (hm : 0 < m) (t : Nat) (x y z : Int) (h : y ≤ x) :
    walks m t (x+1,y-1,z) ≤ walks m t (x,y,z) := by
  have p := good hm t x y z h
  unfold G W at p
  rw [show y-1=y+(-1) by omega]
  omega

/-- At least one step changing only the first two coordinates stays in a positive cluster from any site.
-/
private theorem neighbour (hm : 0 < m) (hi : Inside m (x,y,z)) :
    Inside m (x+1,y+1,z) ∨ Inside m (x+1,y+(-1),z) ∨
    Inside m (x+(-1),y+1,z) ∨ Inside m (x+(-1),y+(-1),z) := by
  simp only [Inside,peak,mass,Nat.max_le] at *
  -- Choose signs that move each nonzero coordinate toward zero.
  by_cases hx : x < 0
  · by_cases hy : y < 0
    · left; omega
    right; left; omega
  by_cases hy : y < 0
  · right; right; left; omega
  right; right; right; omega

/-- Every site in a positive cluster admits walks of arbitrary length. -/
private theorem pos (hm : 0 < m) (hi : Inside m (x,y,z)) (t : Nat) :
    0 < W m t x y z := by
  induction t generalizing x y with
  | zero =>
    simp only [W,walks,if_pos hi]
    decide
  | succ t ih =>
    rw [step,if_pos hi,A]
    -- One inside neighbor suffices for a positive term in the recurrence.
    rcases neighbour hm hi with h|h|h|h
    all_goals have e := ih h; simp only [W] at e ⊢; omega

/-- An outward comparison leaving the cluster gives a strictly positive difference at every length. -/
private theorem boundary (hm : 0 < m) (hi : Inside m (x,y,z))
    (ho : ¬Inside m (x+1,y+(-1),z)) (t : Nat) :
    0 < G m t x y z := by
  rw [G,out ho]
  have := pos hm hi t
  omega

/-- At positive scale and an inside start with y <= x, the loss is strict once the gap
plus twice the remaining time plus two exceeds three times the scale. -/
private theorem strict (m t : Nat) (hm : 0 < m) (x y z : Int) (hxy : y ≤ x)
    (hi : Inside m (x,y,z)) (exit : 3*(m:Int) < x-y+2*(t:Int)+2) :
    0 < G m t x y z := by
  -- A transfer outside gives the strict comparison at once.
  by_cases ho : Inside m (x+1,y+(-1),z)
  · cases t with
    | zero =>
      simp only [Inside,mass] at ho
      omega
    | succ t =>
      -- For equal coordinates the proof must include both a one-step base and a two-step reduction.
      by_cases e : x=y
      · subst y
        cases t with
        | zero =>
          -- In the one-step case the second outward transfer is already outside.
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
          -- Reduce by two rounds and inspect whether the second outward site remains inside.
          refine Int.lt_of_lt_of_le ?_ (two hm hi (good hm t) (good hm (t+1)))
          by_cases h2 : Inside m (x+1+1,x+(-1)+(-1),z)
          · have h4 := strict m t hm _ _ _ (by omega) h2 (by omega)
            have hL : 0 ≤ L m t x z := good hm t _ _ _ (by omega)
            omega
          · have hL : 0 < L m t x z := boundary hm ho h2 t
            have h4 := good hm t (x+1+1) (x+(-1)+(-1)) z (by omega)
            omega
      -- With unequal coordinates follow just one outward term from the sum.
      · exact Int.lt_of_lt_of_le (strict m t hm (x+1) (y+(-1)) z (by omega) ho (by omega))
          (Int.le_trans (positiveTerms (good hm t) (by omega) z) (rec_le hi))
  · exact boundary hm hi ho t
termination_by t

/-- At positive scale, with an inside start and y <= x, transferring one unit from y
to x strictly decreases the number of walks from depth m onward. The transferred start
may be outside. -/
theorem transfer_strict (hm : 0 < m) (ht : depth m ≤ t)
    (hi : Inside m (x,y,z)) (hxy : y ≤ x) :
    walks m t (x+1,y-1,z) < walks m t (x,y,z) := by
  have h := strict m t hm x y z hxy hi (by unfold depth at ht; omega)
  unfold G W at h
  rw [show y-1 = y+(-1) by omega]
  omega

end Synergetics.FCC.Balance
