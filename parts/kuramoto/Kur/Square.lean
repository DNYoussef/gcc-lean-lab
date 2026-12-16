import Kur.Edges

/-!
References. `budget` applies the test direction of Kur.Shear, the test
function of S. Lepsveridze and S. Zhang, arXiv:2608.20010 v1, Section 4,
eq. (14). Kur.FineEdge repeats the argument with finer constants.
-/
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1000000
variable {n : ℕ}
theorem mode (a u : Vec n) :
    0 ≤ ∑ i, ∑ j, cos (a i-a j)*u i*u j := by
  have h := add_nonneg (sq_nonneg (∑ i, cos (a i)*u i)) (sq_nonneg (∑ i, sin (a i)*u i))
  simp only [sq,sum_mul_sum,← sum_add_distrib] at h
  apply h.trans
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [cos_sub]; ring)

theorem corr {a u : Vec n} (hu : ∑ i, u i = 0) :
    ∑ i, ∑ j, correction (cos (a i-a j)) (u i) (u j) ≤ 0 := by
  have e : ∑ i, ∑ j, correction (cos (a i-a j)) (u i) (u j) =
      0.39*(∑ i, u i)^2 - 1.98*(∑ i, ∑ j, cos (a i-a j)*u i*u j) -
      2.37*(∑ i, ∑ j, cos (2*a i-2*a j)*u i*u j) := by
    rw [sq,sum_mul_sum]
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold correction; rw [cos_sq, mul_sub]; ring
  rw [e,hu]
  linarith [mode a u,mode (fun i => 2*a i) u]

def Quarters (a : Vec n) := ∀ i j, cos (a i-a j) = 1 ∨ cos (a i-a j) = 0 ∨ cos (a i-a j) = -1
def score (A : Mat n) (a : Vec n) (i : Fin n) := ∑ j, R (A i j) (cos (a i-a j))

theorem budget {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005) :
    0 ≤ ∑ i, score A a i*(u i)^2 := by
  have e := (shear h).trans (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    edge (ha i j) (hc i j) (hx i) (hx j))
  simp only [mul_add,sum_add_distrib] at e
  have l : (∑ i, ∑ j, R (A i j) (cos (a i-a j))*u i^2) = ∑ i, score A a i*u i^2 := by
    simp only [score,sum_mul]
  have r : (∑ i, ∑ j, R (A i j) (cos (a i-a j))*u j^2) = ∑ i, score A a i*u i^2 := by
    rw [sum_comm]
    simp only [score,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hs j i,← neg_sub (a j),cos_neg]
  linarith [corr (a:=a) hu]

theorem collapse {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (hrow : ∀ i, score A a i < 0) : ∀ i, u i=0 := by
  have g := budget ha hs h hc hu hx
  intro k
  by_contra hk
  have t := sum_pos' (s:=univ) (f:=fun i => -(score A a i*u i^2))
    (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hrow i).le (sq_nonneg _)))
    ⟨k,mem_univ _,neg_pos.mpr (mul_neg_of_neg_of_pos (hrow k) (sq_pos_of_ne_zero hk))⟩
  rw [sum_neg_distrib] at t; linarith

def sameMass (a : Vec n) (i : Fin n) := ∑ j, ((cos (a i-a j))^2+cos (a i-a j))/2
def oppMass (a : Vec n) (i : Fin n) := ∑ j, ((cos (a i-a j))^2-cos (a i-a j))/2
theorem score_eq (A : Mat n) (a : Vec n) (i : Fin n) :
    score A a i = 1.39*n + 3.36*sameMass a i - 1.38*oppMass a i - 2.76*∑ j, A i j := by
  have e : (1.39:ℝ)*n = ∑ _ : Fin n, (1.39:ℝ) := by simp [mul_comm]
  rw [e]
  simp only [score,sameMass,oppMass,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold R; ring

theorem nearSquare {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : ∀ i, u i=0 := by
  apply collapse ha hs h hc hu hx
  intro i
  rw [score_eq]
  linarith [upper i,lower i,hd i,(show (0:ℝ)<n by positivity)]
