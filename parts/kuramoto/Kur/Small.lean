import Kur.Base
open Real Finset
namespace Kur
set_option maxHeartbeats 1200000
def D : ℤ := 10^20
def seed (q i : ℕ) : ℤ :=
  D - D * (2 * 31415926535897932 * (i : ℤ))^2 /
    (2 * (65536 * 10000000000000000 * (q : ℤ))^2)
def twice (a : ℤ) := min D (2*a^2/D-D)
def iter : ℕ → ℤ → ℤ
 | 0,a => a
 | n+1,a => twice (iter n a)
def coeff (q i : ℕ) := iter 16 (seed q i)
def item (l a : ℤ) : ℤ := max 0 (1000000*D^2+l*a*(D-a))
def total (q : ℕ) (l : ℤ) : ℕ → ℤ
 | 0 => 0
 | i+1 => total q l i + item l (coeff q i)
def valid (q : ℕ) (l : ℤ) : Prop :=
  0 ≤ l ∧ l ≤ 4000000 ∧ 10 * total q l q < 6838764 * D^2 * q
instance (q : ℕ) (l : ℤ) : Decidable (valid q l) := by unfold valid; infer_instance

theorem floorErr (x y : ℤ) (hy : 0 < y) :
    |(↑(x/y) : ℝ) - x/(y : ℝ)| ≤ 1 := by
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have A : (↑(x/y) : ℝ) * y ≤ x := by exact_mod_cast Int.ediv_mul_le x hy.ne'
  have B : (x:ℝ) ≤ (↑(x/y)+1 : ℝ)*y := by
    have := Int.emod_lt_of_pos x hy
    have e := Int.ediv_add_emod x y
    have h : x ≤ (x/y+1)*y := by nlinarith
    exact_mod_cast h
  rw [abs_le]
  constructor
  · linarith [(div_le_iff₀ hy').mpr B]
  · linarith [(le_div_iff₀ hy').mpr A]

theorem start {q i : ℕ} (hi : i < q) :
    |(seed q i : ℝ) - D * cos (i * step q / 65536)| ≤ 1000 ∧ |(seed q i : ℝ)| ≤ D := by
  let x := i * step q / 65536
  let y : ℝ := 2 * 31415926535897932 * i / (65536 * 10000000000000000 * q)
  have iq : (i:ℝ) < q := by exact_mod_cast hi
  have ip : (0:ℝ) ≤ i := by positivity
  have qp := ip.trans_lt iq
  have hx : 0 ≤ x := by unfold x step; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have z : (0:ℝ) ≤ (i:ℝ)/q := by positivity
  have z' : (i:ℝ)/q ≤ 1 := by rw [div_le_iff₀ qp]; linarith
  have ex : x = 2 * π / 65536 * ((i:ℝ)/q) := by unfold x step; ring
  have ey : y = 2 * 31415926535897932 / (65536 * 10000000000000000) * ((i:ℝ)/q) := by unfold y; ring
  have hp := mul_le_mul_of_nonneg_right pi_lt_d20.le z
  have hm := mul_le_mul_of_nonneg_right pi_gt_d20.le z
  have hx' : x ≤ 1/10000 := by linarith only [ex,hp,z']
  have xy : y ≤ x ∧ x ≤ y + 1/(10:ℝ)^20 := by
    constructor <;> linarith only [ex,ey,hp,hm,z,z']
  have sq : 0 ≤ x^2-y^2 ∧ x^2-y^2 ≤ 1/(10:ℝ)^20 := by
    constructor
    · nlinarith [xy.1]
    · nlinarith [mul_le_mul_of_nonneg_right (show x-y ≤ 1/(10:ℝ)^20 by linarith [xy.2]) (show 0 ≤ x+y by linarith),xy.1]
  have t := cos_bound (x:=x) (by rw [abs_of_nonneg hx]; linarith)
  rw [abs_of_nonneg hx,abs_le] at t
  have hh := pow_le_pow_left₀ hx hx' 4
  have f := floorErr (D * (2 * 31415926535897932 * (i : ℤ))^2)
    (2 * (65536 * 10000000000000000 * (q : ℤ))^2) (by
      have hq : 0 < q := by omega
      positivity)
  rw [abs_le] at f
  have eq : (↑(D * (2 * 31415926535897932 * (i : ℤ))^2 : ℤ) : ℝ) /
      ↑(2 * (65536 * 10000000000000000 * (q : ℤ))^2 : ℤ) = D * y^2 / 2 := by
    unfold y
    push_cast
    ring
  rw [eq] at f
  change |(seed q i : ℝ) - D * cos x| ≤ 1000 ∧ _
  have U : (seed q i : ℝ) ≤ D := by
    unfold seed
    rw [Int.cast_sub]
    apply sub_le_self
    exact_mod_cast Int.ediv_nonneg (by unfold D; positivity) (by positivity)
  unfold seed at U ⊢
  simp only [Int.cast_sub, D, Int.cast_pow, Int.cast_ofNat,abs_le] at *
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> nlinarith [xy.1]⟩

theorem twiceBound {a : ℤ} {x e : ℝ} (h : |(a:ℝ)-D*cos x| ≤ e)
    (ha : |(a:ℝ)| ≤ D) :
    |(twice a : ℝ)-D*cos (2*x)| ≤ 4*e+1 ∧ |(twice a : ℝ)| ≤ D := by
  have d : (0:ℝ) < D := by norm_num [D]
  have h1 := abs_cos_le_one x
  have u : |(a:ℝ)+D*cos x| ≤ 2*D := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos d]
    nlinarith
  have v := mul_le_mul h u (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul,abs_le] at v
  have f := floorErr (2*a^2) D (by norm_num [D])
  rw [abs_le] at f
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow] at f
  have w : |2*(a:ℝ)^2/(D:ℝ) - 2*D*cos x^2| ≤ 4*e := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ d]; linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ d]; linarith
  have s : |(↑(2*a^2/D : ℤ):ℝ)-D-D*cos (2*x)| ≤ 4*e+1 := by
    rw [abs_le,cos_two_mul] <;> constructor <;> linarith [abs_le.mp w]
  have c := cos_le_one (2*x)
  have z : (0:ℝ) ≤ ↑(2*a^2/D : ℤ) := by
    exact_mod_cast Int.ediv_nonneg (by positivity) (by norm_num [D])
  unfold twice
  rw [Int.cast_min,Int.cast_sub, abs_le,abs_le]
  have sp := abs_le.mp s
  have he := (abs_nonneg _).trans h
  constructor
  · constructor
    · rw [le_sub_iff_add_le,le_min_iff]; constructor <;> nlinarith
    · linarith [min_le_right (D:ℝ) ((↑(2*a^2/D : ℤ):ℝ)-D)]
  · exact ⟨le_min (by linarith) (by linarith),min_le_left _ _⟩

theorem approx {q i : ℕ} (hi : i < q) :
    |(coeff q i : ℝ)/D - cos (i * step q)| ≤ 1/20000000 ∧ |(coeff q i : ℝ)/D| ≤ 1 := by
  have aux (n : ℕ) :
      |(iter n (seed q i) : ℝ)-D*cos (2^n*(i*step q/65536))| ≤ 1001*4^n-1 ∧
      |(iter n (seed q i) : ℝ)| ≤ D := by
    induction n with
    | zero => norm_num [iter]; exact start hi
    | succ n ih =>
      rw [iter,pow_succ',mul_assoc,pow_succ]
      have m := twiceBound ih.1 ih.2
      exact ⟨m.1.trans (by linarith),m.2⟩
  have m := aux 16
  rw [show (2:ℝ)^16*(i*step q/65536)=i*step q by ring] at m
  have d : (0:ℝ) < D := by norm_num [D]
  unfold coeff
  rw [div_sub' d.ne',abs_div, abs_div, abs_of_pos d,div_le_iff₀ d,div_le_iff₀ d]
  exact ⟨m.1.trans (by norm_num [D]),by simpa using m.2⟩
