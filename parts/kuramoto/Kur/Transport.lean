import Kur.Exact
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1200000
variable {n : ℕ}
def P (x : ℝ) := (cos x ^ 2 + cos x)/2
def O (x : ℝ) := (cos x ^ 2 - cos x)/2
def T (x : ℝ) := 1-cos x ^ 2
def kind (x : ℝ) := cos x = 1 ∨ cos x = 0 ∨ cos x = -1
theorem vals {x : ℝ} (h : kind x) :
    0 ≤ P x ∧ P x ≤ 1 ∧ 0 ≤ O x ∧ 0 ≤ T x ∧ P x + O x + T x=1 := by
  rcases h with e|e|e <;> norm_num [P,O,T,e]
theorem trig {x : ℝ} (h : kind x) :
    (cos x=1 ∧ sin x=0) ∨ cos x=0 ∨ (cos x= -1 ∧ sin x=0) := by
  rcases h with e|e|e
  · exact Or.inl ⟨e,by nlinarith [sin_sq_add_cos_sq x]⟩
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr ⟨e,by nlinarith [sin_sq_add_cos_sq x]⟩)
theorem ident {x y : ℝ} (a : kind x) (b : kind y) :
    sin (x-y)*(sin x-sin y) = P x*T y+P y*T x-O x*T y-O y*T x ∧
    P x*O y+P y*O x ≤ O (x-y) := by
  have xx := sin_sq_add_cos_sq x
  have yy := sin_sq_add_cos_sq y
  have prod := congrArg (fun z => z*sin y^2) xx
  unfold P O T
  rw [sin_sub,cos_sub]
  rcases trig a with ⟨u,v⟩|u|⟨u,v⟩ <;> rcases trig b with ⟨w,z⟩|w|⟨w,z⟩ <;>
    simp_all only [zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one] <;>
    constructor <;> nlinarith [sq_nonneg (sin x-sin y)]

def B (d t : ℝ) := b (cos (d+t)) + sin (d+t)*t
theorem pairFlux {d t r : ℝ} (hd : kind d) (ht : |t| ≤ 0.01) (hr : |r| ≤ 2) (zero : cos d = 1 → r=0) :
    B d t + O d + (sin d - sin (d+t))*r ≤ 0.0004 := by
  have k : t^2 ≤ 0.0001 := by nlinarith [abs_nonneg t,sq_abs t]
  have f := smallSin ht
  have w : |sin t*r| ≤ 0.02 := by
    rw [abs_mul]
    linarith [mul_le_mul ((abs_sin_le_abs (x:=t)).trans ht) hr (abs_nonneg _) (by norm_num)]
  have v := one_sub_sq_div_two_le_cos (x:=t)
  have ct := cos_le_one t
  have l : |sin d*(1-cos t)*r| ≤ 0.0001 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ct)]
    have z := mul_le_of_le_one_left (sub_nonneg.mpr ct) (abs_sin_le_one d)
    nlinarith [mul_le_mul z hr (abs_nonneg _) (sub_nonneg.mpr ct)]
  unfold B b O
  rw [cos_add,sin_add]
  rcases trig hd with ⟨e,g⟩|e|⟨e,g⟩
  · rw [e,g,zero e];linarith [abs_le.mp w,f.2.2.2,sq_nonneg (cos t-1)]
  · rw [e]
    have a : |sin d*(t*cos t-sin t)| ≤ 0.007*t^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one d)).trans f.2.1
    linarith [abs_le.mp a,abs_le.mp l,sq_nonneg (sin d*sin t)]
  · rw [e,g];linarith [abs_le.mp w,f.2.2.1,sq_nonneg (cos t-1),sq_nonneg t]

def transTerm (a x y : ℝ) := P x*(a-P y) - O x*T y
theorem transportPair {a x y t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hx : kind x) (hy : kind y) (hd : kind (x-y)) (ht : |t| ≤ 0.01) :
    transTerm a x y + transTerm a y x ≤
      a*(sin (x-y+t)*(sin x-sin y))-a*B (x-y) t + 0.0004 := by
  have i := ident hx hy
  have v (p q : ℝ) (hp : kind p) (hq : kind q) :
      transTerm a p q ≤ a*(P p*T q-O p*T q+P p*O q) := by
    obtain ⟨a1,_,a2,_,_⟩ := vals hp
    obtain ⟨b1,_,_,b2,b3⟩ := vals hq
    unfold transTerm
    linarith [mul_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg a1 b1),
      mul_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg a2 b2),congrArg (fun s => a*P p*s) b3]
  have h0 : cos (x-y) = 1 → sin x-sin y=0 := by
    intro h
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h
    rw [show x = y+k*(2*π) by linarith,sin_add_int_mul_two_pi,sub_self]
  have e := pairFlux hd ht (show |sin x-sin y| ≤ 2 by
    linarith [abs_sub (sin x) (sin y),abs_sin_le_one x,abs_sin_le_one y]) h0
  have z := mul_le_mul_of_nonneg_left e ha.1
  linarith [v x y hx hy,v y x hy hx,mul_le_mul_of_nonneg_left i.2 ha.1,
    congrArg (fun s => a*s) i.1]
