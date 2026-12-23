import Synergetics.WalkWindow

/-!
# Resolving equal exit times at two walls

The square wall and the second diagonal wall have the same first
possible exit time. Compare the losses against the shared diagonal
wall alone. The first possible exit resolves the comparison unless
the start lies on the shared wall. In that case one more step gives
an exact difference. No other walls are imposed in these comparisons.

Compare a square face and a diagonal face with the same earliest exit step,
keeping one common diagonal constraint in both windows. The
three groups of steps for the common wall have sizes 3, 6 and 3.
Those multiplicities come from the directions in [Koutschan2013],
Section 1.2, (1). The two-wall counts depend on the joint changes
of the two distances.

With positive slack at the shared wall, `two_strict` gives fewer
walks in the square window at the first possible exit. Starting
on the shared wall instead gives `two_tie`. One round later the
square window admits more walks, by the exact amount in `two_late`.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164
-/
set_option autoImplicit false
namespace Synergetics.FCC.History
namespace TwoWalls

/-- Number lost to the square wall among walks surviving the common wall. -/
private noncomputable def S (n : Nat) (h k : Int) : Int :=
  (stay n (top h) : Int) - stay n (sq h k)

/-- Number lost to the second diagonal among walks surviving the common wall. -/
noncomputable def diagonalLoss (n : Nat) (h k : Int) : Int :=
  (stay n (top h) : Int) - stay n (diag h k)

/-- Group the twelve steps by the change in slack at the shared diagonal wall. -/
theorem topRec (n : Nat) (h : Int) (hh : 0 <= h) :
    stay (n+1) (top h) =
    3*stay n (top (h-1)) + 6*stay n (top h) + 3*stay n (top (h+1)) := by
  -- A first step shifts the shared slack by half its signed coordinate sum.
  have e (d : Point) (u : Int) (he : H d = 2*u) :
      stay n (pull d (top h)) = stay n (top (h-u)) := by
    apply stay_congr
    intro p _
    simp only [pull,top,H,shift] at he ⊢
    omega
  rw [stay_step _ _ (by simp only [top,H]; omega)]
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [e (1,1,0) 1 (by decide), e (1,-1,0) 0 (by decide)]
  rw [e (-1,1,0) 0 (by decide), e (-1,-1,0) (-1) (by decide)]
  rw [e (1,0,1) 1 (by decide), e (1,0,-1) 0 (by decide)]
  rw [e (-1,0,1) 0 (by decide), e (-1,0,-1) (-1) (by decide)]
  rw [e (0,1,1) 1 (by decide), e (0,1,-1) 0 (by decide)]
  rw [e (0,-1,1) 0 (by decide), e (0,-1,-1) (-1) (by decide)]
  simp only [Int.sub_zero,show ∀ a : Int, a - -1 = a+1 from fun _ => by omega]
  omega

/-- Update the square loss by both slack changes for each first move. -/
private theorem sqRec (n : Nat) (h k : Int) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    S (n+1) h k =
    2*S n (h-1) (k-1) + 2*S n h (k-1) +
    S n (h-1) k + 2*S n h k + S n (h+1) k +
    2*S n h (k+1) + 2*S n (h+1) (k+1) := by
  -- Track the first coordinate as well as the signed sum before grouping the steps.
  have e (d : Point) (u v : Int) (he : H d = 2*u ∧ X d = v) :
      stay n (pull d (sq h k)) = stay n (sq (h-u) (k-v)) := by
    apply stay_congr
    intro p _
    simp only [pull,sq,H,X,shift] at he ⊢
    omega
  unfold S
  rw [topRec _ _ hh,stay_step n (sq h k) (by simp only [sq,H,X]; omega)]
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [e (1,1,0) 1 1 (by decide), e (1,-1,0) 0 1 (by decide)]
  rw [e (-1,1,0) 0 (-1) (by decide), e (-1,-1,0) (-1) (-1) (by decide)]
  rw [e (1,0,1) 1 1 (by decide), e (1,0,-1) 0 1 (by decide)]
  rw [e (-1,0,1) 0 (-1) (by decide), e (-1,0,-1) (-1) (-1) (by decide)]
  rw [e (0,1,1) 1 0 (by decide), e (0,1,-1) 0 0 (by decide)]
  rw [e (0,-1,1) 0 0 (by decide), e (0,-1,-1) (-1) 0 (by decide)]
  simp only [Int.sub_zero,show ∀ a : Int, a - -1 = a+1 from fun _ => by omega]
  omega

/-- Update the diagonal loss by the two diagonal slack changes. -/
theorem diagRec (n : Nat) (h k : Int) (hh : 0 <= h) (hk : 0 <= k) :
    diagonalLoss (n+1) h k =
    diagonalLoss n (h-1) (k-1) + 2*diagonalLoss n h (k-1) +
    2*diagonalLoss n (h-1) k + 2*diagonalLoss n h k + 2*diagonalLoss n (h+1) k +
    2*diagonalLoss n h (k+1) + diagonalLoss n (h+1) (k+1) := by
  -- For the second diagonal replace the first coordinate by half the other signed sum.
  have e (d : Point) (u v : Int) (he : H d = 2*u ∧ J d = 2*v) :
      stay n (pull d (diag h k)) = stay n (diag (h-u) (k-v)) := by
    apply stay_congr
    intro p _
    simp only [pull,diag,H,J,shift] at he ⊢
    omega
  unfold diagonalLoss
  rw [topRec _ _ hh,stay_step n (diag h k) (by simp only [diag,H,J]; omega)]
  simp only [moves,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [e (1,1,0) 1 1 (by decide), e (1,-1,0) 0 0 (by decide)]
  rw [e (-1,1,0) 0 0 (by decide), e (-1,-1,0) (-1) (-1) (by decide)]
  rw [e (1,0,1) 1 0 (by decide), e (1,0,-1) 0 1 (by decide)]
  rw [e (-1,0,1) 0 (-1) (by decide), e (-1,0,-1) (-1) 0 (by decide)]
  rw [e (0,1,1) 1 0 (by decide), e (0,1,-1) 0 1 (by decide)]
  rw [e (0,-1,1) 0 (-1) (by decide), e (0,-1,-1) (-1) 0 (by decide)]
  simp only [Int.sub_zero,show ∀ a : Int, a - -1 = a+1 from fun _ => by omega]
  omega

/-- If the extra wall cannot be crossed by the last step, both losses vanish. -/
private theorem far (n : Nat) (h k : Int) (hk : (n : Int) ≤ k) :
    S n h k = 0 /\ diagonalLoss n h k = 0 := by
  -- The reach bounds on one coordinate and on total absolute displacement handle the two walls
  -- separately.
  have a : stay n (sq h k) = stay n (top h) := by
    apply stay_congr
    intro p hp
    simp only [sq,top,X,Reach] at hp ⊢
    omega
  have b : stay n (diag h k) = stay n (top h) := by
    apply stay_congr
    intro p hp
    simp only [diag,top,J,Reach] at hp ⊢
    omega
  unfold S diagonalLoss
  rw [a,b]
  omega

/-- A start beyond the shared wall contributes no walks to either difference. -/
private theorem over (n : Nat) (h k : Int) (hh : h < 0) :
    S n h k = 0 /\ diagonalLoss n h k = 0 := by
  unfold S diagonalLoss
  rw [stay_fail n (top h) (by simp only [top,H]; omega),
    stay_fail n (sq h k) (by simp only [sq,H]; omega),
    stay_fail n (diag h k) (by simp only [diag,H]; omega)]
  omega

/-- With zero moves and the extra wall already violated, the single empty walk is lost. -/
private theorem hit0 (h : Int) (hh : 0 ≤ h) :
    S 0 h (-1) = 1 /\ diagonalLoss 0 h (-1) = 1 := by
  unfold S diagonalLoss
  rw [stay_zero (top h) (by simp only [top,H]; omega),
    stay_fail 0 (sq h (-1)) (by simp only [sq,X]; omega),
    stay_fail 0 (diag h (-1)) (by simp only [diag,J]; omega)]
  decide

/-- Loss on the first possible exit. Every step must advance toward
the second wall. Group the available moves by progress in H. -/
private theorem hit (n : Nat) (h : Int) (hh : 0 ≤ h) :
    S (n+1) h n = 2*S n (h-1) (n-1) + 2*S n h (n-1) ∧
    diagonalLoss (n+1) h n = diagonalLoss n (h-1) (n-1) + 2*diagonalLoss n h (n-1) := by
  -- All terms except those that approach the extra wall are still too far away.
  have h₁ := far n (h-1) n (by omega)
  have h₂ := far n h n (by omega)
  have h₃ := far n (h+1) n (by omega)
  have h₄ := far n h (n+1) (by omega)
  have h₅ := far n (h+1) (n+1) (by omega)
  rw [sqRec _ _ _ hh (by omega), diagRec _ _ _ hh (by omega)]
  omega

/-- At the first possible exit the positive diagonal loss is at most the square loss. -/
private theorem gain (n : Nat) (h : Int) (hh : 0 ≤ h) :
    0 < diagonalLoss n h ((n : Int)-1) /\ diagonalLoss n h ((n : Int)-1) <= S n h ((n : Int)-1) := by
  induction n generalizing h with
  | zero =>
    have a := hit0 h hh
    change 0 < diagonalLoss 0 h (-1) /\ diagonalLoss 0 h (-1) <= S 0 h (-1)
    omega
  | succ n ih =>
    rw [show ((n+1:Nat):Int)-1 = n by omega]
    have a := hit n h hh
    have b := ih h hh
    -- A step beyond the shared wall contributes zero, even if it approaches the other wall.
    by_cases hz : h-1 < 0
    · have c := over n (h-1) (n-1) hz
      omega
    · have c := ih (h-1) (by omega)
      omega

/-- At zero shared slack each first loss is a power of two. The third identity also tracks slack one. -/
private theorem tie (n : Nat) :
    S n 0 ((n : Int)-1) = 2^n /\ diagonalLoss n 0 ((n : Int)-1) = 2^n /\
    2*diagonalLoss n 1 ((n : Int)-1) - S n 1 ((n : Int)-1) = 2^n := by
  induction n with
  | zero =>
    have a := hit0 0 (by decide)
    have b := hit0 1 (by decide)
    simp only [Int.natCast_zero,show (0:Int)-1 = -1 by decide,Int.pow_zero]
    omega
  | succ n ih =>
    rw [show ((n+1:Nat):Int)-1 = n by omega, Int.pow_succ]
    -- Carry the identities at shared slacks zero and one through the same recurrence.
    have a := hit n 0 (by decide)
    have b := hit n 1 (by decide)
    have c := over n (0-1) (n-1) (by decide)
    rw [show (1:Int)-1 = 0 by decide] at b
    omega

/-- At zero shared slack the next round loses more to the diagonal by the first length times two to that
power. -/
private theorem late (d : Nat) :
    diagonalLoss (d+1) 0 ((d : Int)-1) - S (d+1) 0 ((d : Int)-1) = (d : Int) * 2^d := by
  induction d with
  | zero =>
    unfold diagonalLoss S
    simp only [Int.natCast_zero,show (0:Int)-1 = -1 by decide,
      stay_fail _ (sq 0 (-1)) (by unfold sq X H; decide),
      stay_fail _ (diag 0 (-1)) (by unfold diag J H; decide)]
    omega
  | succ d ih =>
    rw [show ((d+1:Nat):Int)-1 = d by omega, Int.natCast_succ,
      Int.add_mul,Int.pow_succ, ← Int.mul_assoc]
    -- Discard terms beyond the shared wall and those missing the extra wall.
    have a := over (d+1) (0-1) (d-1) (by decide)
    have b := over (d+1) (0-1) d (by decide)
    have c := far (d+1) 0 (d+1) (by omega)
    have e := far (d+1) 1 (d+1) (by omega)
    -- The auxiliary identity at slack one supplies the correction from the preceding tie.
    have t := tie (d+1)
    rw [show ((d+1:Nat):Int)-1 = d by omega, Int.pow_succ] at t
    rw [diagRec _ _ _ (by decide) (by omega),sqRec _ _ _ (by decide) (by omega),
      show (0:Int)+1 = 1 by decide]
    omega

end TwoWalls

open TwoWalls in
/-- With positive slack at the shared diagonal, a square wall removes
more walks than a diagonal wall at their common first exit time. -/
theorem two_strict (k : Nat) (h : Int) (hh : 1 ≤ h) :
    stay (k+1) (sq h k) < stay (k+1) (diag h k) := by
  have a := hit k h (by omega)
  have b := gain k h (by omega)
  have c := gain k (h-1) (by omega)
  have d : diagonalLoss (k+1) h k < S (k+1) h k := by omega
  unfold diagonalLoss S at d
  omega

open TwoWalls in
/-- At zero slack, neither wall removes more walks on the first exit round. -/
theorem two_tie (k : Nat) :
    stay (k+1) (sq 0 k) = stay (k+1) (diag 0 k) := by
  have a := tie (k+1)
  rw [show ((k+1:Nat):Int)-1 = k by omega] at a
  unfold S diagonalLoss at a
  omega

open TwoWalls in
/-- Starting on the shared wall, at length k+2 the diagonal wall has
removed (k+1)*2^(k+1) more walks. See two_tie for equality at k+1. -/
theorem two_late (k : Nat) :
    stay (k+2) (sq 0 k) = stay (k+2) (diag 0 k) + (k+1)*2^(k+1) := by
  change stay (k+1+1) (sq 0 k) = stay (k+1+1) (diag 0 k) + (k+1)*2^(k+1)
  -- Apply the signed loss difference at the first possible exit length plus one.
  have a := late (k+1)
  rw [show ((k+1:Nat):Int)-1 = k by omega] at a
  unfold diagonalLoss S at a
  have e : (((k+1)*2^(k+1) : Nat) : Int) = ((k+1 : Nat) : Int)*2^(k+1) := by
    rw [Int.natCast_mul, Int.natCast_pow]
    rfl
  omega

end Synergetics.FCC.History

