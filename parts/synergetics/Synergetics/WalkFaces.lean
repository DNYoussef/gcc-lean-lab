import Synergetics.WalkRays

/-! # Reachable crystal faces in the original coordinate frame

The coordinates are sorted only at the start. For one face in isolation,
a step word can first cross it one round after its slack in whole steps.

Start at a nonnegative decreasing triple. Each move changes two coordinates
by one unit each. Every coordinate changes by at most one and every signed
sum by at most two.
See [Koutschan2013], Section 1.2, for the FCC move set.
Through the prescribed depth these bounds leave five diagonal
constraints and three coordinate constraints in `atSite_box`.

The proof uses one fixed frame. A face that no walk can cross
by the comparison length imposes no extra restriction. If the
two windows agree through half that length, a single straight
walk admitted only on the larger side can supply the witness in
`distinguish_ray`. When the coordinate sums or third coordinates differ,
the witness also bounds the round in terms of both first coordinates.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.History

/-- Sorted nonnegative start with axis and diagonal bounds and integral top-face slack. -/
def Shape (m : Nat) (a b c h : Int) : Prop :=
  0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ 2*(m:Int) ∧ 0 ≤ h ∧
  2*h = 3*(m:Int) - a - b - c

/-- Read the third displacement coordinate. -/
def Z (p : Point) : Int := p.2.2

/-- The five diagonal and three coordinate inequalities retained in the translated window. -/
def box (m : Nat) (a b c h : Int) : Window := fun p =>
  H p ≤ 2*h ∧ J p ≤ 2*(h+c) ∧ K p ≤ 2*(h+b) ∧ L p ≤ 2*(h+b+c) ∧
  -L p ≤ 2*(h+a) ∧ X p ≤ 2*(m:Int)-a ∧ Y p ≤ 2*(m:Int)-b ∧ Z p ≤ 2*(m:Int)-c

/-- The eight corresponding upper bounds on displacements at the given step budget. -/
def Limits (n : Nat) (p : Point) : Prop :=
  H p ≤ 2*(n:Int) ∧ J p ≤ 2*(n:Int) ∧ K p ≤ 2*(n:Int) ∧ L p ≤ 2*(n:Int) ∧
  -L p ≤ 2*(n:Int) ∧ X p ≤ (n:Int) ∧ Y p ≤ (n:Int) ∧ Z p ≤ (n:Int)

variable {m n : Nat} {a b c h x y z g : Int} {p : Point}

/-- The coordinate and absolute sum bounds imply all eight directional bounds. -/
theorem limits (hp : Reach n p) : Limits n p := by
  simp only [Reach,Limits,H,J,K,L,X,Y,Z] at *
  omega

/-- Express an absolute coordinate sum bound by the eight choices of signs. -/
private theorem abs_bound (x y z r : Int) :
    (x.natAbs:Int)+y.natAbs+z.natAbs ≤ r ↔
      x+y+z ≤ r ∧ x+y-z ≤ r ∧ x-y+z ≤ r ∧ x-y-z ≤ r ∧
      -(x+y+z) ≤ r ∧ -(x+y-z) ≤ r ∧ -(x-y+z) ≤ r ∧ -(x-y-z) ≤ r := by
  omega

/-- Expand crystal membership into axis bounds, signed sums and the parity condition. -/
private theorem inside_iff (m : Nat) (p : Point) :
    Inside m p ↔
    ((X p).natAbs ≤ 2*m ∧ (Y p).natAbs ≤ 2*m ∧ (Z p).natAbs ≤ 2*m) ∧
    (H p ≤ 3*(m:Int) ∧ J p ≤ 3*(m:Int) ∧ K p ≤ 3*(m:Int) ∧ L p ≤ 3*(m:Int) ∧
      -H p ≤ 3*(m:Int) ∧ -J p ≤ 3*(m:Int) ∧ -K p ≤ 3*(m:Int) ∧ -L p ≤ 3*(m:Int)) ∧
    H p % 2 = (m:Int) % 2 := by
  simp only [Inside,peak,mass,Nat.max_le,X,Y,Z,H,J,K,L,← abs_bound]
  omega

/-- Within the depth and displacement bounds the translated membership test reduces to eight
inequalities. -/
theorem atSite_box (hs : Shape m a b c h) (hn : n ≤ depth m) (hp : Reach n p) :
    atSite m (a,b,c) p ↔ box m a b c h p := by
  -- Bound the three omitted negative diagonal directions by the displacement budget.
  have neg : -(H p) ≤ 2*(n:Int) ∧ -(J p) ≤ 2*(n:Int) ∧ -(K p) ≤ 2*(n:Int) := by
    simp only [H,J,K,Reach] at hp ⊢
    omega
  simp only [atSite,inside_iff,box,shift,X,Y,Z,H,J,K,L,Shape,depth,Reach] at *
  omega

/-- Count walks at a valid sorted start by counting words in the reduced window. -/
theorem walk_box (hs : Shape m a b c h) (hn : n ≤ depth m) :
    walks m n (a,b,c) = stay n (box m a b c h) :=
  (stay_atSite m n (a,b,c)).symm.trans (stay_congr fun _ hp => atSite_box hs hn hp)

/-- Each second-window constraint follows from its counterpart or already holds by the step budget. -/
def Fits (m n : Nat) (a b c h x y z g : Int) : Prop :=
  (h ≤ g ∨ (n:Int) ≤ g) ∧
  (h+c ≤ g+z ∨ (n:Int) ≤ g+z) ∧
  (h+b ≤ g+y ∨ (n:Int) ≤ g+y) ∧
  (h+b+c ≤ g+y+z ∨ (n:Int) ≤ g+y+z) ∧
  (h+a ≤ g+x ∨ (n:Int) ≤ g+x) ∧
  (x ≤ a ∨ (n:Int) ≤ 2*(m:Int)-x) ∧
  (y ≤ b ∨ (n:Int) ≤ 2*(m:Int)-y) ∧
  (z ≤ c ∨ (n:Int) ≤ 2*(m:Int)-z)

/-- The face comparisons give inclusion on displacements within the budget. -/
theorem fits_imp (hf : Fits m n a b c h x y z g) (hp : Reach n p) :
    box m a b c h p → box m x y z g p := by
  -- On each face use either the matching comparison or the absolute travel bound.
  have hl := limits hp
  unfold Limits at hl
  unfold Fits at hf
  unfold box
  omega

/-- Require the face comparisons in both directions. -/
def Match (m n : Nat) (a b c h x y z g : Int) : Prop :=
  Fits m n a b c h x y z g ∧ Fits m n x y z g a b c h

/-- A separating round within the depth, with first-coordinate bounds if the sums or
third coordinates differ. Either the length is at most two or membership agrees locally
through half the length. -/
def Distinguish (m : Nat) (a b c x y z : Int) : Prop :=
  ∃ t, (t ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(t:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(t:Int)+x ≤ 3*(m:Int)+2)) ∧ walks m t (a,b,c) ≠ walks m t (x,y,z) ∧
     (t ≤ 2 ∨ ∀ r, Reach (t/2) r → (Inside m (shift (a,b,c) r) ↔ Inside m (shift (x,y,z) r)))

/-- Swapping the two starts preserves the witness conditions. -/
theorem Distinguish.symm (d : Distinguish m a b c x y z) : Distinguish m x y z a b c := by
  obtain ⟨t,ht,ne,hc⟩ := d
  exact ⟨t,⟨ht.1,fun h => (ht.2 (by omega)).symm⟩,Ne.symm ne,hc.imp_right (fun u r hr => (u r hr).symm)⟩

/-- Convert unequal window counts to a witness, using half-length agreement beyond the first two rounds.
-/
theorem distinguish_at (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hn : (n ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(n:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(n:Int)+x ≤ 3*(m:Int)+2))) (agree : 2 < n → Match m (n/2) a b c h x y z g)
    (ne : stay n (box m a b c h) ≠ stay n (box m x y z g)) :
    Distinguish m a b c x y z := by
  refine ⟨n, hn, ?_, ?_⟩
  · rw [walk_box sa hn.1,walk_box sb hn.1]
    exact ne
  -- For longer walks recover the local membership equivalence from both window inclusions.
  · by_cases hsmall : n ≤ 2
    · exact .inl hsmall
    right
    intro p hp
    have u : n/2 ≤ depth m := by omega
    have v := agree (by omega)
    exact (atSite_box sa u hp).trans (Iff.trans
      ⟨fits_imp v.1 hp,fits_imp v.2 hp⟩ (atSite_box sb u hp).symm)

/-- A ray accepted only in the larger window forces strict separation when all comparisons hold. -/
theorem distinguish_ray (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hn : (n ≤ depth m ∧ ((a+b+c ≠ x+y+z ∨ c ≠ z) →
        2*(n:Int)+a ≤ 3*(m:Int)+2 ∧ 2*(n:Int)+x ≤ 3*(m:Int)+2))) (agree : Match m (n/2) a b c h x y z g)
    (fits : Fits m n a b c h x y z g) (d : Point) (hd : d ∈ moves)
    (fail : ¬ box m a b c h (ray d n))
    (ok : ∀ i, i ≤ n → box m x y z g (ray d i)) :
    Distinguish m a b c x y z :=
  distinguish_at sa sb hn (fun _ => agree) (Nat.ne_of_lt
    (stay_strict (fun _ hp => fits_imp fits hp) d hd fail ok))

end Synergetics.FCC.History
