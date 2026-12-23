import Kur.Base

/-!
Kur.Small: exact integer arithmetic that approximates `cos(2*pi*i/q)`, with a proved error bound.

What is proved. The table and its certificate use integers scaled by `D = 10^20`, so that Lean's
kernel can evaluate them exactly (Kur.Checks); the proofs compare those integers with real cosines.
For `i < q`, `seed q i` approximates `D * cos(x)` at the small angle `x = (i * 2*pi/q)/65536`
using the two-term Taylor polynomial.
`twice` approximates the doubling `D cos 2x = 2 (D cos x)^2 / D - D`. `coeff q i` applies `twice`
16 times, which multiplies the angle by `2^16 = 65536` and so reaches `D * cos(i * 2*pi/q)`.
For `i < q`, `start` gives both `|seed - D cos x| <= 1000` and `|seed| <= D`.
The doubling estimate `twiceBound` says that if `a` is within `e` of
`D cos x` and `|a| <= D`, then `twice a` is within `4 e + 1` of `D cos 2x` and `|twice a| <= D`. `approx`:
`|coeff q i / D - cos(i * step q)| <= 1/20000000` for `i < q`. `item`, `total`, `valid` then
state the finite check. For `0 <= l <= 4*10^6`, `valid q l` says (for `q > 0`) that the sum over
`i < q` of `max 0 (1 + (l/10^6) * b(coeff q i / D))`, where `b x = x*(1-x)`, is strictly below
`0.6838764 q`; it is a decidable statement about integers (`l` is a multiplier in millionths).

Idea. Lean's kernel checks the table with integer arithmetic. The proof compares the result with the
real cosine. For `i < q`, the initial angle has scaled Taylor remainder at most
`10^20 * (5/96) * (10^-4)^4 < 521`, and then doubling with the identity
`cos 2x = 2 cos^2 x - 1`. Each doubling raises the error bound from `e` to at most `4e + 1`: the
factor 4 bounds the effect of squaring on `[-D, D]`, and the 1 allows for rounding down. So the
error after 16 doublings is below `1001 * 4^16 - 1`, about `4.3e12`. Dividing by `D`
gives an absolute error below `5e-8`. The proof uses the Taylor bound for `cos`
(`|cos x - (1 - x^2/2)| <= (5/96) x^4` for `|x| <= 1`), the double-angle formula, and the
rounding bound for floor division.

Comparison with the published route. This integer calculation supplies the certificates used by
Kur.Checks and Kur.Apply. We did not search for a published source for it.
-/
open Real Finset
namespace Kur
set_option maxHeartbeats 1200000
/-- The integer scale `10^20`: an integer `a` stands for the real number `a / D`. -/
def D : ℤ := 10^20
/-- For `i < q`, this integer approximates `D * cos(x)` for `x = (i * 2*pi/q)/65536`.
The formula is
`D - floor(D * y^2 / 2)` with `y = 2 * 3.1415926535897932 * i / (65536 * q)`. Here
`3.1415926535897932` is `pi` truncated to 16 decimals (the code writes it as an integer over
`10^16`). For `i < q`, the pi bounds used in `start` give `0 <= x - y <= 1e-20`. -/
def seed (q i : ℕ) : ℤ :=
  D - D * (2 * 31415926535897932 * (i : ℤ))^2 /
    (2 * (65536 * 10000000000000000 * (q : ℤ))^2)
/-- Integer doubling step: `min D (2 a^2 / D - D)`, the integer version of `cos 2x = 2 cos^2 x - 1`
on the scale `D`. Integer division rounds down; the `min` with `D` is harmless because
`cos <= 1`. -/
def twice (a : ℤ) := min D (2*a^2/D-D)
/-- `iter n a` applies `twice` to `a` exactly `n` times. -/
def iter : ℕ → ℤ → ℤ
 | 0,a => a
 | n+1,a => twice (iter n a)
/-- Sixteen doublings of `seed q i`. For `i < q`, the result approximates `D * cos(i * 2*pi/q)`. -/
def coeff (q i : ℕ) := iter 16 (seed q i)
/-- One term of the check, in units of `10^46`: `max 0 (10^6 D^2 + l a (D - a))`, which is
`10^46 * max 0 (1 + r * b(a/D))` for `r = l/10^6` (see `valid_grid`, Kur.Apply). -/
def item (l a : ℤ) : ℤ := max 0 (1000000*D^2+l*a*(D-a))
/-- Running integer total of the items `item l (coeff q i)` over `i < n`. -/
def total (q : ℕ) (l : ℤ) : ℕ → ℤ
 | 0 => 0
 | i+1 => total q l i + item l (coeff q i)
/-- The certificate: multiplier `l` (in millionths) lies in `[0, 4*10^6]` and
`10 * total q l q < 6838764 * D^2 * q`, i.e. the average item is below `0.6838764` on the real
scale. A statement about integers only. -/
def valid (q : ℕ) (l : ℤ) : Prop :=
  0 ≤ l ∧ l ≤ 4000000 ∧ 10 * total q l q < 6838764 * D^2 * q
/-- `valid q l` is decidable by integer comparisons. On concrete inputs, `decide +kernel` proves a
certificate when those comparisons evaluate to true. -/
instance (q : ℕ) (l : ℤ) : Decidable (valid q l) := by unfold valid; infer_instance

/-- Rounding bound: for `y > 0`, integer division `x / y` (rounded down) differs from the real
quotient `x / y` by at most 1. -/
theorem floorErr (x y : ℤ) (hy : 0 < y) :
    |(↑(x/y) : ℝ) - x/(y : ℝ)| ≤ 1 := by
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  -- floor times y is at most x, and x is below (floor + 1) times y (remainder < y)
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

/-- The seed. For `i < q`, `seed q i` is within 1000 of `D * cos(i * step q / 65536)` and at most
`D` in absolute value. Reason: with `x` the exact angle and `y` its 16-digit-pi version, the pi bounds
give `0 <= x - y <= 1e-20` and `x <= 1e-4`; the scaled Taylor error `D (5/96) x^4` is below 521;
factoring `x^2 - y^2` bounds the scaled change `D (x^2 - y^2)/2` by 0.5; and the floor costs at most
1. The total is below 1000. -/
theorem start {q i : ℕ} (hi : i < q) :
    |(seed q i : ℝ) - D * cos (i * step q / 65536)| ≤ 1000 ∧ |(seed q i : ℝ)| ≤ D := by
  -- x is the tiny angle, y the same with pi replaced by 3.1415926535897932; x <= 1/10000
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
  -- pi is bracketed by 3.14159265358979323846 < pi < ...847, so y <= x <= y + 1e-20
  have xy : y ≤ x ∧ x ≤ y + 1/(10:ℝ)^20 := by
    constructor <;> linarith only [ex,ey,hp,hm,z,z']
  -- hence 0 <= x^2 - y^2 <= 1e-20, because x^2 - y^2 = (x - y)(x + y) and x + y <= 1
  have sq : 0 ≤ x^2-y^2 ∧ x^2-y^2 ≤ 1/(10:ℝ)^20 := by
    constructor
    · nlinarith [xy.1]
    · nlinarith [mul_le_mul_of_nonneg_right (show x-y ≤ 1/(10:ℝ)^20 by linarith [xy.2]) (show 0 ≤ x+y by linarith),xy.1]
  -- Taylor: |cos x - (1 - x^2/2)| <= (5/96) x^4, and x^4 <= 1e-16
  have t := cos_bound (x:=x) (by rw [abs_of_nonneg hx]; linarith)
  rw [abs_of_nonneg hx,abs_le] at t
  have hh := pow_le_pow_left₀ hx hx' 4
  -- rounding error of the integer division in `seed` is at most 1
  have f := floorErr (D * (2 * 31415926535897932 * (i : ℤ))^2)
    (2 * (65536 * 10000000000000000 * (q : ℤ))^2) (by
      have hq : 0 < q := by omega
      positivity)
  rw [abs_le] at f
  -- the real value of that quotient is D y^2 / 2
  have eq : (↑(D * (2 * 31415926535897932 * (i : ℤ))^2 : ℤ) : ℝ) /
      ↑(2 * (65536 * 10000000000000000 * (q : ℤ))^2 : ℤ) = D * y^2 / 2 := by
    unfold y
    push_cast
    ring
  rw [eq] at f
  change |(seed q i : ℝ) - D * cos x| ≤ 1000 ∧ _
  -- seed <= D: a nonnegative integer is subtracted from D
  have U : (seed q i : ℝ) ≤ D := by
    unfold seed
    rw [Int.cast_sub]
    apply sub_le_self
    exact_mod_cast Int.ediv_nonneg (by unfold D; positivity) (by positivity)
  unfold seed at U ⊢
  simp only [Int.cast_sub, D, Int.cast_pow, Int.cast_ofNat,abs_le] at *
  -- add the three error bounds (Taylor, x^2 - y^2, floor) for the first claim; the second claim
  -- |seed| <= D follows from seed <= D and seed >= D (1 - x^2/2) - 1 >= -D
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> nlinarith [xy.1]⟩

/-- One doubling. If `|a - D cos x| <= e` and `|a| <= D`, then `|twice a - D cos 2x| <= 4 e + 1`
and `|twice a| <= D`. Reason: `a^2 - D^2 cos^2 x = (a - D cos x)(a + D cos x)` has size at most
`e * 2D`; so `2a^2/D` is within `4e` of `2D cos^2 x`; the floor adds 1; and
`D cos 2x = 2 D cos^2 x - D`. The `min` with `D` cannot increase the error because
`D cos 2x <= D`; the lower bound `-D` holds since `2a^2/D >= 0`. -/
theorem twiceBound {a : ℤ} {x e : ℝ} (h : |(a:ℝ)-D*cos x| ≤ e)
    (ha : |(a:ℝ)| ≤ D) :
    |(twice a : ℝ)-D*cos (2*x)| ≤ 4*e+1 ∧ |(twice a : ℝ)| ≤ D := by
  have d : (0:ℝ) < D := by norm_num [D]
  -- |a + D cos x| <= 2 D, and |a - D cos x| <= e, so the product is at most 2 D e in size
  have h1 := abs_cos_le_one x
  have u : |(a:ℝ)+D*cos x| ≤ 2*D := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos d]
    nlinarith
  have v := mul_le_mul h u (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul,abs_le] at v
  -- rounding error of 2 a^2 / D (floor) is at most 1
  have f := floorErr (2*a^2) D (by norm_num [D])
  rw [abs_le] at f
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow] at f
  -- dividing the product bound by D: |2 a^2 / D - 2 D cos^2 x| <= 4 e
  have w : |2*(a:ℝ)^2/(D:ℝ) - 2*D*cos x^2| ≤ 4*e := by
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ d]; linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ d]; linarith
  -- subtract D and use cos 2x = 2 cos^2 x - 1: |floor(2a^2/D) - D - D cos 2x| <= 4 e + 1
  have s : |(↑(2*a^2/D : ℤ):ℝ)-D-D*cos (2*x)| ≤ 4*e+1 := by
    rw [abs_le,cos_two_mul] <;> constructor <;> linarith [abs_le.mp w]
  have c := cos_le_one (2*x)
  have z : (0:ℝ) ≤ ↑(2*a^2/D : ℤ) := by
    exact_mod_cast Int.ediv_nonneg (by positivity) (by norm_num [D])
  -- now the `min D _`: capping at D cannot increase the error since D cos 2x <= D; and
  -- |twice a| <= D because the min is at most D and the floor term 2a^2/D is nonnegative
  unfold twice
  rw [Int.cast_min,Int.cast_sub, abs_le,abs_le]
  have sp := abs_le.mp s
  have he := (abs_nonneg _).trans h
  constructor
  · constructor
    · rw [le_sub_iff_add_le,le_min_iff]; constructor <;> nlinarith
    · linarith [min_le_right (D:ℝ) ((↑(2*a^2/D : ℤ):ℝ)-D)]
  · exact ⟨le_min (by linarith) (by linarith),min_le_left _ _⟩

/-- The cosine table. For `i < q`: `|coeff q i / D - cos(i * step q)| <= 1/20000000` and
`|coeff q i / D| <= 1`. Reason: by induction, after `n` doublings the error is at most
`1001 * 4^n - 1` (start `1000`; `4 (1001 * 4^n - 1) + 1 <= 1001 * 4^(n+1) - 1`), the angle is
`2^n * x`, and for `n = 16`, `2^16 * x = i * step q`; `1001 * 4^16 / D` is below `5e-8`. -/
theorem approx {q i : ℕ} (hi : i < q) :
    |(coeff q i : ℝ)/D - cos (i * step q)| ≤ 1/20000000 ∧ |(coeff q i : ℝ)/D| ≤ 1 := by
  -- invariant after n doublings: error <= 1001 * 4^n - 1 against D cos(2^n x), and |value| <= D
  have aux (n : ℕ) :
      |(iter n (seed q i) : ℝ)-D*cos (2^n*(i*step q/65536))| ≤ 1001*4^n-1 ∧
      |(iter n (seed q i) : ℝ)| ≤ D := by
    -- base case n = 0 is `start`; step: apply `twiceBound` and use e -> 4 e + 1
    induction n with
    | zero => norm_num [iter]; exact start hi
    | succ n ih =>
      rw [iter,pow_succ',mul_assoc,pow_succ]
      have m := twiceBound ih.1 ih.2
      exact ⟨m.1.trans (by linarith),m.2⟩
  have m := aux 16
  rw [show (2:ℝ)^16*(i*step q/65536)=i*step q by ring] at m
  have d : (0:ℝ) < D := by norm_num [D]
  -- divide the error by D: 1001 * 4^16 - 1 < 5e-8 * D
  unfold coeff
  rw [div_sub' d.ne',abs_div, abs_div, abs_of_pos d,div_le_iff₀ d,div_le_iff₀ d]
  exact ⟨m.1.trans (by norm_num [D]),by simpa using m.2⟩
