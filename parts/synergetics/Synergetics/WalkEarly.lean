import Synergetics.WalkFaces
import Synergetics.WalkFirstWall

/-! # Comparing the first reachable faces

Each straight witness violates a face from one site and stays inside
from the other. The inequalities also certify a shared window for
shorter closed walks. The tied first exits use an exact count.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History

variable {m : Nat} {a b c h x y z g : Int}

theorem earlier_H (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hh : h < g) (hx : a = x ∨ (h ≤ 2*(m:Int)-a ∧ h < 2*(m:Int)-x)) :
    Distinguish m a b c x y z := by
  let n := (h).toNat + 1
  refine distinguish_ray (n := n) sa sb ?_ ?_ ?_ (0,1,1) (by decide) ?_ ?_
  · simp only [Shape,depth,n] at *
    omega
  · unfold Shape at sa sb
    simp only [Match,Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [box,ray,H,J,K,L,X,Y,Z,n,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega
  · intro i hi
    unfold Shape at sa sb
    unfold n at hi
    simp only [box,ray,H,J,K,L,X,Y,Z,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega

theorem early_square (sa : Shape m a b c h) (sb : Shape m x y z g)
    (ha : x < a) (hk : 2*(m:Int)-a < h) (hg : 2*(m:Int)-a < g) :
    Distinguish m a b c x y z := by
  let n := (2*(m:Int)-a).toNat + 1
  refine distinguish_ray (n := n) sa sb ?_ ?_ ?_ (1,-1,0) (by decide) ?_ ?_
  · simp only [Shape,depth,n] at *
    omega
  · unfold Shape at sa sb
    simp only [Match,Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [box,ray,H,J,K,L,X,Y,Z,n,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega
  · intro i hi
    unfold Shape at sa sb
    unfold n at hi
    simp only [box,ray,H,J,K,L,X,Y,Z,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega

theorem earlier_J (sa : Shape m a b c h) (sb : Shape m x y z h)
    (hc : c < z) (hx : a = x ∨ (h+c ≤ 2*(m:Int)-a ∧ h+c < 2*(m:Int)-x)) :
    Distinguish m a b c x y z := by
  let n := (h+c).toNat + 1
  refine distinguish_ray (n := n) sa sb ?_ ?_ ?_ (0,1,-1) (by decide) ?_ ?_
  · simp only [Shape,depth,n] at *
    omega
  · unfold Shape at sa sb
    simp only [Match,Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [box,ray,H,J,K,L,X,Y,Z,n,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega
  · intro i hi
    unfold Shape at sa sb
    unfold n at hi
    simp only [box,ray,H,J,K,L,X,Y,Z,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega

theorem earlier_X (sa : Shape m a b c h) (sb : Shape m x y z h)
    (ha : x < a) (hk : 2*(m:Int)-a ≤ h+c) (hz : 2*(m:Int)-a < h+z) :
    Distinguish m a b c x y z := by
  let n := (2*(m:Int)-a).toNat + 1
  refine distinguish_ray (n := n) sa sb ?_ ?_ ?_ (1,-1,0) (by decide) ?_ ?_
  · simp only [Shape,depth,n] at *
    omega
  · unfold Shape at sa sb
    simp only [Match,Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [box,ray,H,J,K,L,X,Y,Z,n,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega
  · intro i hi
    unfold Shape at sa sb
    unfold n at hi
    simp only [box,ray,H,J,K,L,X,Y,Z,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega

theorem same_J (sa : Shape m a b c h) (sb : Shape m x y z h)
    (ha : x < a) (hc : c = z) :
    Distinguish m a b c x y z := by
  let n := (min (2*(m:Int)-a) (h+b)).toNat + 1
  refine distinguish_ray (n := n) sa sb ?_ ?_ ?_ (1,-1,0) (by decide) ?_ ?_
  · simp only [Shape,depth,n] at *
    omega
  · unfold Shape at sa sb
    simp only [Match,Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [Fits,n]
    omega
  · unfold Shape at sa sb
    simp only [box,ray,H,J,K,L,X,Y,Z,n,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega
  · intro i hi
    unfold Shape at sa sb
    unfold n at hi
    simp only [box,ray,H,J,K,L,X,Y,Z,Int.mul_one,Int.mul_zero,Int.mul_neg]
    omega

theorem simultaneous (sa : Shape m a b c h) (sb : Shape m x y z g)
    (hh : h < g) (h1 : h < 2*(m:Int)-a) (h2 : h = 2*(m:Int)-x) :
    Distinguish m a b c x y z := by
  let k := h.toNat
  refine distinguish_at (n := k+1) sa sb ?_ ?_ ?_
  · simp only [Shape,depth,k] at *
    omega
  · intro _
    unfold Shape at sa sb
    simp only [Match,Fits,k]
    omega
  · unfold Shape at sa sb
    have e : (k:Int) = h := by unfold k; omega
    have A : stay (k+1) (box m a b c h) = stay (k+1)
        (fun p => H p ≤ 2*(k:Int) ∧ J p ≤ 2*(k+c) ∧ K p ≤ 2*(k+b) ∧
                  L p ≤ 2*(k+c+b)) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box
      omega
    have B : stay (k+1) (box m x y z g) = stay (k+1) (fun p => X p ≤ (k:Int)) := by
      apply stay_congr
      intro p hp
      have l := limits hp
      unfold Limits at l
      unfold box
      omega
    rw [A,B]
    exact first_different k c b (by omega) (by omega)

theorem unequal_H (sa : Shape m a b c h) (sb : Shape m x y z g) (hh : h < g) :
    Distinguish m a b c x y z := by
  by_cases e : a = x
  · exact earlier_H sa sb hh (.inl e)
  by_cases ha : x < a
  · by_cases lt : 2*(m:Int)-a < h
    · exact early_square sa sb ha lt (by omega)
    exact earlier_H sa sb hh (.inr (by omega))
  by_cases lt : 2*(m:Int)-x < h
  · exact (early_square sb sa (by omega) (by omega) lt).symm
  by_cases tie : h = 2*(m:Int)-x
  · exact simultaneous sa sb hh (by omega) tie
  exact earlier_H sa sb hh (.inr (by omega))

end Synergetics.FCC.History
