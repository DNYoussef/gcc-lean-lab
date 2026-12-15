import Synergetics.RationalTrig

/-!
# Polynomial kernel certificate for the eight-dimensional kissing bound

This is a finite Delsarte bound. The six positive kernels are unnormalized
Gegenbauer polynomials in a dot product. To avoid assuming their positivity
we add one coordinate at a time. Each addition formula below is a polynomial
identity. Its coefficients are nonnegative and its factors in the two
new scalar coordinates are identical functions of their respective inputs.

The LP test is a classical sharp bound for the kissing number in eight
dimensions. This file proves an upper bound on finite spherical codes.
It makes no claim of optimal packing density.
-/

set_option autoImplicit false
namespace Synergetics.RationalTrig
noncomputable section
namespace Kissing

/- K is homogeneous in the two input vectors. Here a,b are the original
squared lengths, t their dot product and m the original dimension.
R is the one-coordinate factor in the addition formula. -/

def K0 (_m _a _b _t : ℝ) : ℝ :=
  1

def K1 (_m _a _b t : ℝ) : ℝ :=
  t

def K2 (m a b t : ℝ) : ℝ :=
  m*t^2 - a*b

def K3 (m a b t : ℝ) : ℝ :=
  (m+2)*t^3 - 3*a*b*t

def K4 (m a b t : ℝ) : ℝ :=
  (m+4)*(m+2)*t^4 - 6*(m+2)*a*b*t^2 + 3*(a*b)^2

def K5 (m a b t : ℝ) : ℝ :=
  (m+6)*(m+4)*t^5 - 10*(m+4)*a*b*t^3 + 15*(a*b)^2*t

def K6 (m a b t : ℝ) : ℝ :=
  (m+8)*(m+6)*(m+4)*t^6 - 15*(m+6)*(m+4)*a*b*t^4 + 45*(m+4)*(a*b)^2*t^2 - 15*(a*b)^3

def R0 (_m _a _x : ℝ) : ℝ :=
  1

def R1 (_m _a x : ℝ) : ℝ :=
  x

def R2 (m a x : ℝ) : ℝ :=
  m*x^2 - a

def R3 (m a x : ℝ) : ℝ :=
  m*x^3 - 3*a*x

def R4 (m a x : ℝ) : ℝ :=
  m*(m+2)*x^4 - 6*(m+2)*a*x^2 + 3*a^2

def R5 (m a x : ℝ) : ℝ :=
  m*(m+2)*x^5 - 10*(m+2)*a*x^3 + 15*a^2*x

def R6 (m a x : ℝ) : ℝ :=
  m*(m+2)*(m+4)*x^6 - 15*(m+2)*(m+4)*a*x^4 + 45*(m+4)*a^2*x^2 - 15*a^3

set_option maxHeartbeats 18000000 in
private theorem add1 (m a b t x y : ℝ) :
    (1) * K1 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      (1) * K0 m a b t * R1 m a x * R1 m b y +
      (1) * K1 m a b t * R0 (m+2) a x * R0 (m+2) b y := by
  unfold K0 R0 K1 R1
  ring

set_option maxHeartbeats 18000000 in
private theorem add2 (m a b t x y : ℝ) :
    (m) * K2 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      (1) * K0 m a b t * R2 m a x * R2 m b y +
      (2*m*(m+1)) * K1 m a b t * R1 (m+2) a x * R1 (m+2) b y +
      (m+1) * K2 m a b t * R0 (m+4) a x * R0 (m+4) b y := by
  unfold K0 R0 K1 R1 K2 R2
  ring

set_option maxHeartbeats 18000000 in
private theorem add3 (m a b t x y : ℝ) :
    (m*(m+2)) * K3 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      (m+2) * K0 m a b t * R3 m a x * R3 m b y +
      (3*m) * K1 m a b t * R2 (m+2) a x * R2 (m+2) b y +
      (3*(m+2)*(m+3)) * K2 m a b t * R1 (m+4) a x * R1 (m+4) b y +
      (m*(m+3)) * K3 m a b t * R0 (m+6) a x * R0 (m+6) b y := by
  unfold K0 R0 K1 R1 K2 R2 K3 R3
  ring

set_option maxHeartbeats 18000000 in
private theorem add4 (m a b t x y : ℝ) :
    (m*(m+2)*(m+4)) * K4 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      (m+4) * K0 m a b t * R4 m a x * R4 m b y +
      (4*m*(m+3)*(m+4)) * K1 m a b t * R3 (m+2) a x * R3 (m+2) b y +
      (6*(m+2)*(m+3)) * K2 m a b t * R2 (m+4) a x * R2 (m+4) b y +
      (4*m*(m+3)*(m+4)*(m+5)) * K3 m a b t * R1 (m+6) a x * R1 (m+6) b y +
      (m*(m+3)*(m+5)) * K4 m a b t * R0 (m+8) a x * R0 (m+8) b y := by
  unfold K0 R0 K1 R1 K2 R2 K3 R3 K4 R4
  ring

set_option maxHeartbeats 18000000 in
private theorem add5 (m a b t x y : ℝ) :
    (m*(m+2)*(m+4)*(m+6)) * K5 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      ((m+4)*(m+6)) * K0 m a b t * R5 m a x * R5 m b y +
      (5*m*(m+6)) * K1 m a b t * R4 (m+2) a x * R4 (m+2) b y +
      (10*(m+2)*(m+5)*(m+6)) * K2 m a b t * R3 (m+4) a x * R3 (m+4) b y +
      (10*m*(m+4)*(m+5)) * K3 m a b t * R2 (m+6) a x * R2 (m+6) b y +
      (5*m*(m+5)*(m+6)*(m+7)) * K4 m a b t * R1 (m+8) a x * R1 (m+8) b y +
      (m*(m+2)*(m+5)*(m+7)) * K5 m a b t * R0 (m+10) a x * R0 (m+10) b y := by
  unfold K0 R0 K1 R1 K2 R2 K3 R3 K4 R4 K5 R5
  ring

set_option maxHeartbeats 18000000 in
private theorem add6 (m a b t x y : ℝ) :
    (m*(m+2)*(m+4)*(m+6)*(m+8)) * K6 (m+1) (a+x^2) (b+y^2) (t+x*y) =
      ((m+6)*(m+8)) * K0 m a b t * R6 m a x * R6 m b y +
      (6*m*(m+5)*(m+6)*(m+8)) * K1 m a b t * R5 (m+2) a x * R5 (m+2) b y +
      (15*(m+2)*(m+5)*(m+8)) * K2 m a b t * R4 (m+4) a x * R4 (m+4) b y +
      (20*m*(m+4)*(m+5)*(m+7)*(m+8)) * K3 m a b t * R3 (m+6) a x * R3 (m+6) b y +
      (15*m*(m+5)*(m+6)*(m+7)) * K4 m a b t * R2 (m+8) a x * R2 (m+8) b y +
      (6*m*(m+2)*(m+5)*(m+7)*(m+8)*(m+9)) * K5 m a b t * R1 (m+10) a x * R1 (m+10) b y +
      (m*(m+2)*(m+5)*(m+7)*(m+9)) * K6 m a b t * R0 (m+12) a x * R0 (m+12) b y := by
  unfold K0 R0 K1 R1 K2 R2 K3 R3 K4 R4 K5 R5 K6 R6
  ring

variable {I : Type*} [Fintype I]

/-- A positive semidefinite kernel, tested on arbitrary real weights. -/
def Pos (f : I → I → ℝ) : Prop :=
  ∀ w : I → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * f i j

namespace Pos
variable {f g : I → I → ℝ}

theorem plus (hf : Pos f) (hg : Pos g) : Pos (fun i j => f i j + g i j) := by
  intro w
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (hf w) (hg w)

theorem scaled (hf : Pos f) {c : ℝ} (hc : 0 ≤ c) : Pos (fun i j => c * f i j) := by
  intro w
  convert mul_nonneg hc (hf w) using 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weighted (hf : Pos f) (x : I → ℝ) : Pos (fun i j => f i j * x i * x j) := by
  intro w
  convert hf (fun i => w i * x i) using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem unscale {c : ℝ} (hc : 0 < c) (hf : Pos (fun i j => c * f i j)) : Pos f := by
  intro w
  apply nonneg_of_mul_nonneg_right _ hc
  convert hf w using 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem one : Pos (fun _ _ : I => (1 : ℝ)) := by
  intro w
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem vanishes (h : ∀ i j, f i j = 0) : Pos f := by
  intro w
  simp [h]

end Pos

/-- Simultaneous positivity in degrees zero through six. -/
structure Certified (m : ℝ) (a : I → ℝ) (t : I → I → ℝ) : Prop where
  k0 : Pos (fun i j => K0 m (a i) (a j) (t i j))
  k1 : Pos (fun i j => K1 m (a i) (a j) (t i j))
  k2 : Pos (fun i j => K2 m (a i) (a j) (t i j))
  k3 : Pos (fun i j => K3 m (a i) (a j) (t i j))
  k4 : Pos (fun i j => K4 m (a i) (a j) (t i j))
  k5 : Pos (fun i j => K5 m (a i) (a j) (t i j))
  k6 : Pos (fun i j => K6 m (a i) (a j) (t i j))

private theorem start (x : I → ℝ) :
    Certified 1 (fun i => x i^2) (fun i j => x i*x j) := by
  constructor
  · exact Pos.one
  · simpa only [K1, one_mul] using Pos.one.weighted x
  · apply Pos.vanishes; intro i j; unfold K2; ring
  · apply Pos.vanishes; intro i j; unfold K3; ring
  · apply Pos.vanishes; intro i j; unfold K4; ring
  · apply Pos.vanishes; intro i j; unfold K5; ring
  · apply Pos.vanishes; intro i j; unfold K6; ring

set_option maxHeartbeats 1500000 in
private theorem extend {m : ℝ} {a : I → ℝ} {t : I → I → ℝ}
    (hm : 0 < m) (h : Certified m a t) (x : I → ℝ) :
    Certified (m+1) (fun i => a i + x i^2) (fun i j => t i j + x i*x j) := by
  constructor
  · exact Pos.one
  · apply Pos.unscale (c := 1) (by positivity)
    simp only [add1]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 1) (by positivity)).weighted (fun i => R0 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := 1) (by positivity)).weighted (fun i => R1 m (a i) (x i))
  · apply Pos.unscale (c := m) (by positivity)
    simp only [add2]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k2.scaled (c := m+1) (by positivity)).weighted (fun i => R0 (m+4) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 2*m*(m+1)) (by positivity)).weighted (fun i => R1 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := 1) (by positivity)).weighted (fun i => R2 m (a i) (x i))
  · apply Pos.unscale (c := m*(m+2)) (by positivity)
    simp only [add3]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k3.scaled (c := m*(m+3)) (by positivity)).weighted (fun i => R0 (m+6) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k2.scaled (c := 3*(m+2)*(m+3)) (by positivity)).weighted (fun i => R1 (m+4) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 3*m) (by positivity)).weighted (fun i => R2 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := m+2) (by positivity)).weighted (fun i => R3 m (a i) (x i))
  · apply Pos.unscale (c := m*(m+2)*(m+4)) (by positivity)
    simp only [add4]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k4.scaled (c := m*(m+3)*(m+5)) (by positivity)).weighted (fun i => R0 (m+8) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k3.scaled (c := 4*m*(m+3)*(m+4)*(m+5)) (by positivity)).weighted (fun i => R1 (m+6) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k2.scaled (c := 6*(m+2)*(m+3)) (by positivity)).weighted (fun i => R2 (m+4) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 4*m*(m+3)*(m+4)) (by positivity)).weighted (fun i => R3 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := m+4) (by positivity)).weighted (fun i => R4 m (a i) (x i))
  · apply Pos.unscale (c := m*(m+2)*(m+4)*(m+6)) (by positivity)
    simp only [add5]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k5.scaled (c := m*(m+2)*(m+5)*(m+7)) (by positivity)).weighted (fun i => R0 (m+10) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k4.scaled (c := 5*m*(m+5)*(m+6)*(m+7)) (by positivity)).weighted (fun i => R1 (m+8) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k3.scaled (c := 10*m*(m+4)*(m+5)) (by positivity)).weighted (fun i => R2 (m+6) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k2.scaled (c := 10*(m+2)*(m+5)*(m+6)) (by positivity)).weighted (fun i => R3 (m+4) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 5*m*(m+6)) (by positivity)).weighted (fun i => R4 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := (m+4)*(m+6)) (by positivity)).weighted (fun i => R5 m (a i) (x i))
  · apply Pos.unscale (c := m*(m+2)*(m+4)*(m+6)*(m+8)) (by positivity)
    simp only [add6]
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k6.scaled (c := m*(m+2)*(m+5)*(m+7)*(m+9)) (by positivity)).weighted (fun i => R0 (m+12) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k5.scaled (c := 6*m*(m+2)*(m+5)*(m+7)*(m+8)*(m+9)) (by positivity)).weighted (fun i => R1 (m+10) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k4.scaled (c := 15*m*(m+5)*(m+6)*(m+7)) (by positivity)).weighted (fun i => R2 (m+8) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k3.scaled (c := 20*m*(m+4)*(m+5)*(m+7)*(m+8)) (by positivity)).weighted (fun i => R3 (m+6) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k2.scaled (c := 15*(m+2)*(m+5)*(m+8)) (by positivity)).weighted (fun i => R4 (m+4) (a i) (x i))
    refine Pos.plus ?_ ?_
    case refine_2 =>
      exact (h.k1.scaled (c := 6*m*(m+5)*(m+6)*(m+8)) (by positivity)).weighted (fun i => R5 (m+2) (a i) (x i))
    exact (h.k0.scaled (c := (m+6)*(m+8)) (by positivity)).weighted (fun i => R6 m (a i) (x i))

/-- Positive semidefiniteness of the first six unnormalized solid kernels
in every positive dimension. -/
theorem positive {n : ℕ} (p : I → Fin (n+1) → ℝ) :
    Certified ((n : ℝ)+1) (fun i => q (p i)) (fun i j => p i ⬝ᵥ p j) := by
  induction n with
  | zero =>
    simpa [q, dotProduct, sq] using
      start (fun i => p i 0)
  | succ n ih =>
    let t : I → Fin (n+1) → ℝ := fun i j => p i j.succ
    have he := extend (by positivity) (ih t) (fun i => p i 0)
    simp only [q, dotProduct, Fin.sum_univ_succ, Nat.cast_succ, t, sq] at he ⊢
    simpa only [add_comm] using he

/-- A positive multiple of the degree-six sphere code polynomial. -/
def test (t : ℝ) : ℝ := 1680 * (t+1) * (2*t+1)^2 * t^2 * (2*t-1)

theorem expansion (t : ℝ) :
    test t - 126 =
      1008 * K1 8 1 1 t + 450 * K2 8 1 1 t + 936 * K3 8 1 1 t +
      133 * K4 8 1 1 t + 120 * K5 8 1 1 t + 5 * K6 8 1 1 t := by
  unfold test K1 K2 K3 K4 K5 K6
  ring

theorem nonpos {t : ℝ} (lo : -1 ≤ t) (hi : t ≤ 1/2) : test t ≤ 0 := by
  have hp : 0 ≤ t+1 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem lower (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1) :
    126 * (Fintype.card I : ℝ)^2 ≤ ∑ i, ∑ j, test (p i ⬝ᵥ p j) := by
  have cert := positive (n := 7) p
  norm_num [h] at cert
  have hp : Pos (fun i j => test (p i ⬝ᵥ p j) - 126) := by
    simp only [expansion]
    exact (((((cert.k1.scaled (c := 1008) (by norm_num)).plus
        (cert.k2.scaled (c := 450) (by norm_num))).plus
        (cert.k3.scaled (c := 936) (by norm_num))).plus
        (cert.k4.scaled (c := 133) (by norm_num))).plus
        (cert.k5.scaled (c := 120) (by norm_num))).plus
        (cert.k6.scaled (c := 5) (by norm_num))
  have e := hp (fun _ => 1)
  simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_nonneg] at e
  calc
    _ = (Fintype.card I : ℝ) * (Fintype.card I * (126:ℝ)) := by ring
    _ ≤ _ := e

theorem upper (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1 / 2) :
    ∑ i, ∑ j, test (p i ⬝ᵥ p j) ≤ 30240 * (Fintype.card I : ℝ) := by
  classical
  calc
    _ ≤ ∑ i : I, ∑ j : I, if i = j then (30240:ℝ) else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · next he =>
        subst j
        change test (q (p i)) ≤ _
        rw [h]
        norm_num [test]
      · next he =>
        apply nonpos _ (sep i j he)
        have e := q_nonneg (p i + p j)
        rw [q, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_comm (p j) (p i)] at e
        unfold q at h
        linarith [h i, h j]
    _ = _ := by simp [mul_comm]

end Kissing

/-- Kissing upper bound in dimension eight. The assumptions describe
a finite family of unit directions with pairwise chord lengths at least
one. Indexing by a type also covers the empty family. -/
theorem kissing_eight {I : Type*} [Fintype I] (p : I → Fin 8 → ℝ)
    (h : ∀ i, q (p i) = 1) (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) :
    Fintype.card I ≤ 240 := by
  have hle := (Kissing.lower p h).trans (Kissing.upper p h sep)
  by_contra! hb
  have hh : (240:ℝ) < Fintype.card I := by exact_mod_cast hb
  nlinarith

end
end Synergetics.RationalTrig
