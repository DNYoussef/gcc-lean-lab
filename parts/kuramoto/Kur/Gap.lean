import Kur.Flow
import Kur.Row
open Real Finset
namespace Kur
set_option maxHeartbeats 1100000
variable {n : ℕ}

theorem eliminate {p o N : ℝ} (hn : 0 < N) (hp : p ≤ 0.65*N)
    (ht : p*(0.712*N-p)-o*(N-p-o) ≤ 0.0002*N^2) :
    1.39*N+3.36*p-1.38*o < 2.76*(0.712*N) := by
  by_contra! h
  have nn := sq_pos_of_pos hn
  by_cases m : p ≤ 0.30*N
  · let d := 56*p/23-7189*N/17250
    have a : o ≤ d := by unfold d; linarith
    have b : 0 ≤ N-p-d-o := by unfold d;linarith
    have c := mul_nonneg (sub_nonneg.mpr a) b
    unfold d at c
    linarith [sq_nonneg (p-551343*N/1947500)]
  · have w := mul_nonneg (sub_nonneg.mpr (le_of_not_ge m)) (sub_nonneg.mpr hp)
    linarith [sq_nonneg (o-(N-p)/2),
      mul_nonneg hn.le (sub_nonneg.mpr (le_of_not_ge m)),
      mul_nonneg hn.le (sub_nonneg.mpr hp)]

theorem globalRow {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712)
    (nontriv : ∃ i j, cos (a i-a j) ≠ 1) : ∀ k, score A a k < 0 := by
  obtain ⟨i,j,v⟩ := nontriv
  intro k
  have w : ∃ l, cos (a l-a k) ≠ 1 := by
    by_contra! bad
    obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (bad i)
    obtain ⟨s,hs'⟩ := (cos_eq_one_iff _).mp (bad j)
    apply v
    rw [cos_eq_one_iff]
    exact ⟨r-s,by push_cast; linarith⟩
  obtain ⟨l,g⟩ := w
  have p := big ha hs h hc hx hd k l g
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  have z := eliminate (by positivity) p (flux ha hs h hc hx hd k)
  rw [score_eq]
  linarith [hd k]

theorem narrow {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (hd : Dense A 0.712) : ∀ i j, 0 < A i j → cos ((a+u) i-(a+u) j)=1 := by
  by_cases v : ∃ i j, cos (a i-a j) ≠ 1
  · have z := collapse ha hs h hc hu hx (globalRow ha hs h hc hx hd v)
    apply exactSquare ha h
    simpa only [Quarters,Pi.add_apply,z,add_zero] using hc
  push_neg at v
  have e (i j : Fin n) : sin ((a+u) i-(a+u) j) = sin (u i-u j) := by
    obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (v i j)
    rw [show (a+u) i-(a+u) j = u i-u j+r*(2*π) by simp only [Pi.add_apply];linarith,
        sin_add_int_mul_two_pi]
  have s := stationary h u
  simp_rw [e] at s
  have pp (i j : Fin n) := (smallSin (show |u i-u j| ≤ 0.01 by
    linarith [abs_sub (u i) (u j),hx i,hx j])).2.2.1
  have f (i j : Fin n) : 0 ≤ A i j*(sin (u i-u j)*(u i-u j)) := by
    apply mul_nonneg (ha i j).1; linarith [pp i j,sq_nonneg (u i-u j)]
  intro i j hij
  have s' := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => f i j))).mp s i (mem_univ _)
  have w := (sum_eq_zero_iff_of_nonneg (fun j _ => f i j)).mp s' j (mem_univ _)
  have y := (mul_eq_zero.mp w).resolve_left hij.ne'
  have l : u i=u j := by nlinarith [pp i j]
  simp only [Pi.add_apply,l,add_sub_add_right_eq_sub,v]

theorem balanced {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : ∀ i j, 0 < A i j → cos ((a+u) i-(a+u) j)=1 := by
  have z := nearSquare hn ha hs h hc hu hx upper lower hd
  apply exactSquare ha h
  simpa only [Quarters,Pi.add_apply,z,add_zero] using hc
