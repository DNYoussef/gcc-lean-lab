import Kur.Base
open Real Finset
noncomputable section
namespace Kur
variable {q n : ℕ}
def center (a : Fin q) := a.val * step q
def K (l : ℝ) (a b : Fin q) := F l (center a-center b)
theorem sym (l : ℝ) (a b : Fin q) : K l a b = K l b a := by
  unfold K F
  rw [← neg_sub (center a),cos_neg]
theorem row (l : ℝ) (a : Fin q) : ∑ b, K l a b = grid q l := by
  haveI : NeZero q := ⟨by have := a.isLt; omega⟩
  have d : (q:ℝ)*step q = 2*π := by
    unfold step
    have : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    field_simp
  rw [← Equiv.sum_comp (Equiv.addLeft a) (K l a),grid,Finset.sum_range]
  refine sum_congr rfl fun b _ => ?_
  change K l a (a+b) = F l (center b)
  rw [sym]
  unfold K center
  rw [Fin.val_add]
  by_cases h : a.val+b.val < q
  · rw [Nat.mod_eq_of_lt h,Nat.cast_add,add_mul,add_sub_cancel_left]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.cast_sub (by omega),Nat.cast_add]
  rw [show ((a.val:ℝ)+b.val-q)*step q-a.val*step q=b.val*step q-2*π by linarith]
  unfold F
  rw [cos_sub_two_pi]

def count (z : Fin n → Fin q) (a : Fin q) : ℝ := ∑ i : Fin n, if z i = a then (1:ℝ) else 0
def err (z : Fin n → Fin q) (a : Fin q) := count z a - n/(q:ℝ)
def imbalance (z : Fin n → Fin q) := ∑ a, |err z a|
theorem grouping (z : Fin n → Fin q) (f : Fin q → ℝ) :
    ∑ i, f (z i) = ∑ a, count z a * f a := by
  simp only [count,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a i => if z i = a then f a else 0)]
  simp
theorem err_zero (z : Fin n → Fin q) (hq : 0 < q) : ∑ a, err z a = 0 := by
  have h := grouping z (fun _ => 1)
  simp at h
  have h' : (q:ℝ) ≠ 0 := by positivity
  simp [err,sum_sub_distrib,← h,h']
  field_simp
  ring
theorem population (z : Fin n → Fin q) (hq : 0 < q) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) :
    ∑ i, ∑ j, K l (z i) (z j) ≤ (n:ℝ)*(n/(q:ℝ))*grid q l + imbalance z ^ 2 := by
  have h := err_zero z hq
  have p := grouping z (fun _ => 1)
  simp at p
  let r := (n:ℝ)/q
  have key (a b : Fin q) : err z a * (err z b * (K l a b - 1)) ≤ |err z a| * |err z b| := by
    have k : |K l a b - 1| ≤ 1 := by
      unfold K F
      rw [abs_le]
      constructor
      · linarith [le_max_left (0:ℝ) (1+l*Kur.b (cos (center a-center b)))]
      · rw [sub_le_iff_le_add,max_le_iff]
        unfold Kur.b
        constructor
        · norm_num
        · nlinarith [mul_nonneg hl (sq_nonneg (cos (center a-center b)-1/2))]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) k
  have e (a b : Fin q) :
      count z a * (count z b * K l a b) ≤
      r*(count z b*K l a b) + r*(err z a * K l a b) + err z a * err z b +
        |err z a| * |err z b| := by
    have w := key a b
    unfold err at *
    unfold r
    linarith
  have col (b : Fin q) : ∑ a, K l a b = grid q l := by
    simp_rw [fun a => sym l a b]
    exact row l b
  have m := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ => e a b))
  have g1 : (∑ a, ∑ b, r*(count z b*K l a b)) = r*((n:ℝ)*grid q l) := by
    rw [sum_comm]
    simp_rw [← mul_sum,col,← sum_mul,← p]
  have g2 : (∑ a, ∑ b, r*(err z a*K l a b)) = 0 := by
    simp_rw [← mul_sum,row,← sum_mul,h,zero_mul,mul_zero]
  simp only [sum_add_distrib] at m
  rw [g1,g2] at m
  have ag : (∑ i, ∑ j, K l (z i) (z j)) = ∑ a, ∑ b, count z a * (count z b * K l a b) := by
    rw [grouping z (fun a => ∑ j, K l a (z j))]
    simp_rw [fun a => grouping z (K l a),mul_sum]
  rw [ag]
  apply m.trans
  simp only [← mul_sum,h,mul_zero,sum_const_zero,← sum_mul]
  unfold imbalance r; exact le_of_eq (by ring)
