import Kur.Gap

/-!
References. For simple graphs with (delta + 1)/n >= 0.717, K. P. O'Keeffe,
arXiv:2611.40684 v1, Theorem 1 (unrefereed), proves that every local minimum
of the energy is synchronized. `Dense A mu` (row sums, diagonal included, at
least mu n) matches that (delta + 1)/n convention for a simple graph with
ones on the diagonal. `sync712` is a local, conditional result: symmetric
weights in [0, 1], density 0.712, and states within a max-norm box of
centered offsets around a quarter-turn configuration (`Around`). Checked in
the arXiv PDF 2026-12-16.
-/
namespace Kur
open Real Finset
variable {n : ℕ}
def Sync (θ : Vec n) : Prop := ∀ i j, ∃ k : ℤ, θ i-θ j=k*(2*π)
theorem common {A : Mat n} {θ : Vec n} {μ : ℝ} (ha : UnitBox A) (hd : Dense A μ)
    (m : 1/2 < μ) (e : ∀ i j, 0 < A i j → cos (θ i-θ j)=1) : Sync θ := by
  intro i j
  have pair : ∃ k, 0 < A i k ∧ 0 < A j k := by
    by_contra! g
    have h (k : Fin n) : A i k+A j k ≤ 1 := by
      rcases le_or_gt (A i k) 0 with h|h
      · linarith [(ha j k).2]
      linarith [(ha i k).2,g k h]
    have u := sum_le_sum (s:=univ) fun k _ => h k
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    linarith [hd i,hd j,mul_lt_mul_of_pos_right m (show (0:ℝ)<n by positivity)]
  obtain ⟨k,s,t⟩ := pair
  obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (e i k s)
  obtain ⟨z,hz⟩ := (cos_eq_one_iff _).mp (e j k t)
  exact ⟨r-z,by push_cast; linarith⟩

def Around (θ : Vec n) (δ : ℝ) : Prop :=
  ∃ a u : Vec n, θ = a+u ∧ Quarters a ∧ (∑ i, u i)=0 ∧ ∀ i, |u i| ≤ δ
theorem centerOffsets {θ a u : Vec n} {δ : ℝ} (hn : 0 < n)
    (he : θ=a+u) (hc : Quarters a) (w : ∀ i j, |u i-u j| ≤ δ) : Around θ δ := by
  let m := (∑ i, u i)/(n:ℝ)
  have p : (0:ℝ)<n := by positivity
  have r : (n:ℝ)*m = ∑ i, u i := by unfold m; field_simp
  refine ⟨fun i => a i+m,fun i => u i-m,?_,?_,?_,?_⟩
  · ext i; rw [he]; simp only [Pi.add_apply]; ring
  · intro i j
    simp only [add_sub_add_right_eq_sub]
    exact hc i j
  · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r,sub_self]
  · intro i
    have t := (abs_sum_le_sum_abs (s:=univ) (fun j => u i-u j)).trans
      (sum_le_sum (s:=univ) fun j _ => w i j)
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,← r,
      ← mul_sub,abs_mul,abs_of_pos p] at t
    exact le_of_mul_le_mul_left t p

theorem sync712 {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hc : Around θ 0.005) (hd : Dense A 0.712) : Sync θ := by
  obtain ⟨a,u,rfl,c,z,w⟩ := hc
  exact common ha hd (by norm_num) (narrow ha hs h c z w hd)
end Kur
