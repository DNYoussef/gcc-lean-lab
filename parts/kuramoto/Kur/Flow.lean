import Kur.Transport
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem flux {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712) (k : Fin n) :
    sameMass a k * (0.712*n - sameMass a k) - oppMass a k * (n - sameMass a k - oppMass a k)
      ≤ 0.0002*(n:ℝ)^2 := by
  let x : Vec n := fun i => a i-a k
  have c (i) : kind (x i) := hc i k
  have d (i j) : x i-x j = a i-a j := by unfold x; ring
  have pp : (∑ i, P (x i)) = sameMass a k := by
    exact sum_congr rfl fun i _ => by unfold P x; rw [← neg_sub (a i),cos_neg]
  have oo : (∑ i, O (x i)) = oppMass a k := by
    exact sum_congr rfl fun i _ => by unfold O x; rw [← neg_sub (a i),cos_neg]
  have tt : (∑ i, T (x i)) = n - sameMass a k - oppMass a k := by
    have z := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => (vals (c i)).2.2.2.2)
    rw [sum_add_distrib,sum_add_distrib,pp,oo,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at z
    linarith
  let M : Mat n := fun i j => transTerm (A i j) (x i) (x j)
  have e (i j) : M i j+M j i ≤
      A i j*(sin ((a+u) i-(a+u) j)*(sin (x i)-sin (x j))) -
      (A i j*b (cos ((a+u) i-(a+u) j))+A i j*(sin ((a+u) i-(a+u) j)*(u i-u j)))+0.0004 := by
    have v := transportPair (ha i j) (c i) (c j) (by rw [d]; exact hc i j)
      ((abs_sub (u i) (u j)).trans (by linarith [hx i,hx j]))
    rw [B,d,show a i-a j+(u i-u j)=(a+u) i-(a+u) j by simp only [Pi.add_apply];ring] at v
    unfold M
    rw [hs j i]
    linarith
  have f := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => e i j
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at f
  have s := stationary h (fun i => sin (x i))
  have r := stationary h u
  have t := trace (second h)
  unfold traceB at t
  have w : ∑ i, ∑ j, M j i = ∑ i, ∑ j, M i j := sum_comm
  have low (i : Fin n) :
      P (x i)*(0.712*n - sameMass a k) - O (x i)*(n-sameMass a k-oppMass a k) ≤ ∑ j, M i j := by
    simp only [M,transTerm,← mul_sum,sum_sub_distrib,pp,tt]
    gcongr <;> first | exact (vals (c i)).1 | exact hd i
  have g := sum_le_sum (s:=univ) (fun i _ => low i)
  rw [sum_sub_distrib,← sum_mul,← sum_mul,pp,oo] at g
  linarith
