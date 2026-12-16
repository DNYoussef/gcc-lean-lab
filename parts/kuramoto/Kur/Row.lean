import Kur.Transport
noncomputable section
namespace Kur
open Real Finset
variable {n : ℕ}
theorem rows {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (j : Fin n) :
    0 ≤ ∑ l, A j l*cos (θ j-θ l) ∧ ∑ l, A j l*sin (θ j-θ l)=0 := by
  let v : Vec n := fun i => if i=j then 1 else 0
  have t := second h v
  have w := stationary h v
  have f (g : ℝ → ℝ) : (∑ i, ∑ l, (A i l*g (θ i-θ l)*v i+A l i*g (θ l-θ i)*v l)) =
      2*(∑ l, A j l*g (θ j-θ l)) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i l => A l i*g (θ l-θ i)*v l)]
    simp [v,mul_ite,← two_mul]
  constructor
  · have r : 0 ≤ 2*(∑ l, A j l*cos (θ j-θ l)) := by
      rw [← f]
      apply t.trans
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      rw [hs l i,← neg_sub (θ l),cos_neg]
      by_cases e : i=j <;> by_cases g : l=j <;> simp [v,e,g] <;> try linarith [(ha j j).1]
    linarith
  · have r : (0:ℝ) = 2*(∑ l, A j l*sin (θ j-θ l)) := by
      rw [← f,← w]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [hs l i,← neg_sub (θ l),sin_neg];ring
    linarith

theorem big {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712)
    (k j : Fin n) (diff : cos (a j-a k) ≠ 1) : sameMass a k ≤ 0.65*n := by
  let d := a j-a k
  let L := fun t => -cos d*cos t - sin d*sin t
  have rr := rows ha hs h j
  have lo : 0 ≤ ∑ l, A j l * L ((a+u) j-(a+u) l) := by
    have e : (∑ l, A j l * L ((a+u) j-(a+u) l)) =
        -cos d * (∑ l, A j l*cos ((a+u) j-(a+u) l)) -
         sin d * (∑ l, A j l*sin ((a+u) j-(a+u) l)) := by
      simp only [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold L;ring
    rw [e,rr.2,mul_zero,sub_zero]
    apply mul_nonneg _ rr.1
    unfold d
    rcases hc j k with e|e|e
    · exact (diff e).elim
    · linarith
    · linarith
  have p (l : Fin n) : A j l * L ((a+u) j-(a+u) l) ≤
      2 - 1.99*P (a k-a l) - A j l := by
    have id (t : ℝ) : L t = -cos (t-d) := by unfold L;rw [cos_sub t d];ring
    rw [id]
    have lp := ha j l
    rcases hc k l with e|e|e
    · obtain ⟨b,hb⟩ := (cos_eq_one_iff _).mp e
      rw [show (a+u) j-(a+u) l-d = (u j-u l)+b*(2*π) by unfold d; simp only [Pi.add_apply]; linarith,
        cos_add_int_mul_two_pi,P,e]
      have z : |u j-u l| ≤ 0.01 := (abs_sub _ _).trans (by linarith [hx j,hx l])
      have m : 0.99 ≤ cos (u j-u l) := by
        nlinarith [sq_abs (u j-u l),abs_nonneg (u j-u l),one_sub_sq_div_two_le_cos (x:=u j-u l)]
      linarith [mul_le_mul_of_nonneg_left m lp.1]
    all_goals
      rw [P,e]
      linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos ((a+u) j-(a+u) l-d)) lp.1]
  have g := lo.trans (sum_le_sum (s:=univ) (fun i _ => p i))
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  change (∑ l, P (a k-a l)) ≤ _
  linarith [hd j, show (0:ℝ) ≤ n by positivity]
