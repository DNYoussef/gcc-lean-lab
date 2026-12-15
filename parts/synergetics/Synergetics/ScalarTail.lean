import Synergetics.ScalarFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding simultaneous hits on the two leading diagonal faces

Condition on the second diagonal direction. Among the letters giving
each value in that direction, at most a third have positive increment
toward the first face. A deterministic exponential bound on the two-wall
recurrence converts this into a bound on excluded words.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

-- These two recurrences follow the same decomposition as WalkTwoWalls.
private def D (n : Nat) (h k : Int) : Int :=
  (stay n (top h) : Int) - stay n (diag h k)

private theorem topRec (n : Nat) (h : Int) (hh : 0 ≤ h) :
    stay (n+1) (top h) =
    3*stay n (top (h-1)) + 6*stay n (top h) + 3*stay n (top (h+1)) := by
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

private theorem diagRec (n : Nat) (h k : Int) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    D (n+1) h k =
    D n (h-1) (k-1) + 2*D n h (k-1) +
    2*D n (h-1) k + 2*D n h k + 2*D n (h+1) k +
    2*D n h (k+1) + D n (h+1) (k+1) := by
  have e (d : Point) (u v : Int) (he : H d = 2*u ∧ J d = 2*v) :
      stay n (pull d (diag h k)) = stay n (diag (h-u) (k-v)) := by
    apply stay_congr
    intro p _
    simp only [pull,diag,H,J,shift] at he ⊢
    omega
  unfold D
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


private def joint (n : ℕ) (h j : ℤ) := loss n j - D n h j

private theorem joint_mono {h g : ℤ} (lh : h ≤ g) (j : ℤ) (n : ℕ) :
    joint n g j ≤ joint n h j := by
  have v : dropCount n (top h) (cap J j) ≤ dropCount n (top g) (cap J j) :=
    drop_mono _ (fun _ _ => by unfold top; omega)
  change D n h j ≤ D n g j at v
  unfold joint
  omega

private theorem loss_rec {j : ℤ} (hj : 0 ≤ j) (n : ℕ) :
    loss (n+1) j = 3 * (loss n (j-1) + 2*loss n j + loss n (j+1)) := by
  simp only [loss,topRec n j hj,pow_succ]
  push_cast
  ring

private theorem joint_neg {j : ℤ} (hj : j < 0) (n : ℕ) (h : ℤ) :
    joint n h j = loss n h := by
  have z := stay_fail n (top j) (by simp only [top,H]; omega)
  have w := stay_fail n (diag h j) (by simp only [diag,J]; omega)
  rw [joint,loss,D,z,w,loss]
  omega

private def triple (n : ℕ) (h j : ℤ) := joint n (h-1) j + 2*joint n h j

private theorem joint_step {h j : ℤ} (hh : 0 ≤ h) (hj : 0 ≤ j) (n : ℕ) :
    joint (n+1) h j ≤ triple n h (j-1) + 2*triple n h j + triple n h (j+1) := by
  have u := joint_mono (show h ≤ h+1 by omega) j n
  have v := joint_mono (show h ≤ h+1 by omega) (j+1) n
  have w := joint_mono (show h-1 ≤ h by omega) (j+1) n
  unfold triple
  unfold joint at *
  rw [loss_rec hj,diagRec _ _ _ hh hj]
  omega

private theorem joint_step_neg {h j : ℤ} (hh : 0 ≤ h) (hj : j < 0) (n : ℕ) :
    joint (n+1) h j ≤ 4*triple n h j := by
  unfold triple
  rw [joint_neg hj,joint_neg hj,joint_neg hj,loss_rec hh]
  have u := loss_le (h := h) (j := h+1) n (by omega)
  have v := loss_le (h := h-1) (j := h) n (by omega)
  omega

private theorem triple_step (n : ℕ) (h j : ℤ) (hh : 0 ≤ h)
    (ih : ∀ r : ℤ, joint n r j * 9^n * 4^(r+1).toNat ≤ loss n j * 10^n * 3^(r+1).toNat) :
    triple n h j * 9^(n+1) * 4^(h+1).toNat ≤
      3 * (loss n j * 10^(n+1) * 3^(h+1).toNat) := by
  have a := ih (h-1)
  have b := ih h
  rw [sub_add_cancel] at a
  unfold triple
  rw [show (h+1).toNat = h.toNat + 1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
  rw [show (h+1).toNat = h.toNat + 1 by omega,pow_succ,pow_succ] at b
  linarith only [a,b]

private theorem bound (n : ℕ) (h j : ℤ) :
    joint n h j * 9^n * 4^(h+1).toNat ≤ loss n j * 10^n * 3^(h+1).toNat := by
  induction n generalizing h j with
  | zero =>
    by_cases hh : 0 ≤ h
    · have e : stay 0 (diag h j) = stay 0 (top j) := by
        apply stay_congr
        intro p hp
        rw [reach_start hp]
        simp only [diag,H,J,top]
        omega
      have a : joint 0 h j = 0 := by
        simp only [joint,D,loss,e,stay_zero (top h) (by simp only [top,H]; omega),pow_zero]
        omega
      rw [a,zero_mul,zero_mul]
      exact mul_nonneg (mul_nonneg (loss_nonneg _ _) (by positivity)) (by positivity)
    · have z : joint 0 h j ≤ loss 0 j := sub_le_self _ (drop_nonneg 0 (top h) (cap J j))
      simpa [show (h+1).toNat = 0 by omega] using z
  | succ n ih =>
    by_cases hh : 0 ≤ h
    · have tr (u : ℤ) := triple_step n h u hh (fun r => ih r u)
      by_cases hj : 0 ≤ j
      · have z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (joint_step hh hj n) (by positivity : 0 ≤ (9:ℤ)^(n+1)))
          (by positivity : 0 ≤ (4:ℤ)^(h+1).toNat)
        rw [loss_rec hj]
        linarith only [z,tr (j-1),tr j,tr (j+1)]
      · have z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (joint_step_neg hh (by omega : j < 0) n)
            (by positivity : 0 ≤ (9:ℤ)^(n+1)))
          (by positivity : 0 ≤ (4:ℤ)^(h+1).toNat)
        have e : loss (n+1) j = 12*loss n j := by
          have zero : ¬ top j (0,0,0) := by simp only [top,H]; omega
          rw [loss,loss,stay_fail _ _ zero,stay_fail _ _ zero,pow_succ]
          push_cast
          ring
        rw [e]
        linarith only [z,tr j]
    · have u : joint (n+1) h j ≤ loss (n+1) j :=
        sub_le_self _ (drop_nonneg _ (top h) (cap J j))
      simp only [show (h+1).toNat = 0 by omega,pow_zero,mul_one]
      exact (mul_le_mul_of_nonneg_right u (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _) (loss_nonneg _ _))


private theorem fixed_power_ratio (n : ℕ) (hn : 300 ≤ n) :
    (7:ℤ)^5 * (10^5*3^2)^n ≤ (9^5*4^2)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [pow_succ _ n,pow_succ _ n,← mul_assoc]
    exact mul_le_mul ih (by decide) (by positivity) (by positivity)

private theorem tail_ratio {n r : ℕ} (hn : 300 ≤ n) (hr : 2*n ≤ 5*r) :
    7 * (10:ℤ)^n * 3^r ≤ 9^n * 4^r := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  have e := mul_le_mul (fixed_power_ratio n hn)
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) (by decide : (3:ℤ) ≤ 4) t)
    (by positivity) (by positivity)
  simp only [mul_pow,← pow_mul] at e
  apply le_of_pow_le_pow_left₀ (show 5 ≠ (0:ℕ) by decide) (by positivity)
  simp only [mul_pow,← pow_mul,Nat.mul_comm n 5,Nat.mul_comm r 5,ht,pow_add]
  linarith only [e]

/-- A stronger quantitative estimate near the square-exit regime.
All counts and inequalities are integral. -/
theorem J_six_sevenths {n : ℕ} {h : ℤ} (hn : 300 ≤ n)
    (far : 2*(n:ℤ) ≤ 5*(h+1)) (j : ℤ) :
    6 * loss n j ≤ 7 * dropCount n (top h) (cap J j) := by
  have e := bound n h j
  have r := tail_ratio (r := (h+1).toNat) hn (by omega)
  have a := mul_le_mul_of_nonneg_left r (loss_nonneg n j)
  have z : 7 * joint n h j ≤ loss n j := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (9:ℤ)^n*4^(h+1).toNat)
    linarith only [a,e]
  change 6*loss n j ≤ 7*D n h j
  unfold joint at z
  omega

end
end Synergetics.FCC.History.Scalar
