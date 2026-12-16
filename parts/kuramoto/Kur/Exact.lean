import Kur.Square

/-!
References. `exactSquare` is known for simple graphs: S. Lepsveridze and
S. Zhang, arXiv:2608.20010 v1, Section 6, Lemma 11 (an exact quarter-turn
local minimum has every edge inside one cluster), and K. P. O'Keeffe,
arXiv:2611.40684, whose abstract says a cubic calculation settles the square
states. The argument here (the trace test from Kur.Stability) is different
from Lemma 11's test function and allows weights in [0, 1]. Checked in the
arXiv PDF and abstract page 2026-12-16.
-/
open Real Finset Filter Topology
noncomputable section
namespace Kur
variable {n : ℕ}
set_option maxHeartbeats 900000
theorem tsumZero (f : Mat n) (h : ∀ i j, f i j ≤ 0) (h' : 0 ≤ ∑ i, ∑ j, f i j) :
    ∀ i j, f i j = 0 := by
  have a (i : Fin n) : ∑ j, f i j ≤ 0 := sum_nonpos fun j _ => h i j
  have t := le_antisymm (sum_nonpos fun i _ => a i) h'
  intro i j
  exact (sum_eq_zero_iff_of_nonpos (s:=univ) (fun k _ => h i k)).mp
    ((sum_eq_zero_iff_of_nonpos (s:=univ) (fun k _ => a k)).mp t i (mem_univ _)) j (mem_univ _)

theorem nearby {A : Mat n} {θ : Vec n} (m : IsLocalMin (energy A) θ) (v : Vec n) :
    ∃ t : ℝ, 0 < sin t ∧ energy A θ ≤ energy A (fun i => θ i-t*v i) ∧
      (energy A θ ≤ energy A (fun i => θ i+t*v i)) ∧
      (energy A θ = energy A (fun i => θ i+t*v i) →
        IsLocalMin (energy A) (fun i => θ i+t*v i)) := by
  have p : ∀ᶠ y in 𝓝 θ, energy A θ ≤ energy A y := m
  have g : Continuous (fun t : ℝ => fun i => θ i+t*v i) := by fun_prop
  have u : Tendsto (fun t : ℝ => fun i => θ i+t*v i) (𝓝[>] 0) (𝓝 θ) := by
    simpa using (g.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have neg := (lineMin m (fun i => -v i)).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  apply Eventually.exists (f:=𝓝[>] (0:ℝ))
  filter_upwards [u.eventually p,u.eventually p.eventually_nhds,neg,self_mem_nhdsWithin,
    (gt_mem_nhds pi_pos).filter_mono nhdsWithin_le_nhds] with t hp hh hn ht hlt
  refine ⟨sin_pos_of_pos_of_lt_pi ht hlt,?_,hp,?_⟩
  · simpa [sub_eq_add_neg] using hn
  · intro e
    change ∀ᶠ y in 𝓝 _, energy A _ ≤ energy A y
    rw [← e]
    exact hh

theorem exactSquare {A : Mat n} {θ : Vec n} (ha : UnitBox A)
    (m : IsLocalMin (energy A) θ) (hc : Quarters θ) :
    ∀ i j, 0 < A i j → cos (θ i-θ j)=1 := by
  have z := tsumZero (fun i j => A i j * b (cos (θ i-θ j))) (by
    intro i j
    apply mul_nonpos_of_nonneg_of_nonpos (ha i j).1
    rcases hc i j with e|e|e <;> norm_num [b,e]) (trace (second m))
  have good (i j : Fin n) (h : 0 < A i j) : cos (θ i-θ j)=1 ∨ cos (θ i-θ j)=0 := by
    have t := (mul_eq_zero.mp (z i j)).resolve_left h.ne'
    unfold b at t
    rcases mul_eq_zero.mp t with e|e
    · exact Or.inr e
    · exact Or.inl (by linarith)
  intro i j hij
  rcases good i j hij with r|r
  · exact r
  let v : Vec n := fun k => if cos (θ i-θ k)=1 then 1 else 0
  have same (k l : Fin n) (h : cos (θ k-θ l)=1) : v k=v l := by
    obtain ⟨w,hw⟩ := (cos_eq_one_iff _).mp h
    have e : cos (θ i-θ k)=cos (θ i-θ l) := by
      rw [show θ i-θ k=θ i-θ l-w*(2*π) by linarith,cos_sub_int_mul_two_pi]
    simp [v,e]
  obtain ⟨t,ht,hm,hp,hl⟩ := nearby m v
  let y := fun i => θ i+t*v i
  let x := fun i => θ i-t*v i
  have unchanged (k l : Fin n) (e : cos (θ k-θ l)=1) : y k-y l = θ k-θ l := by
    unfold y; rw [same k l e]; ring
  have flat : energy A y+energy A x=2*energy A θ := by
    simp only [energy,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rcases (ha k l).1.eq_or_lt with e|e
    · simp [← e]
    rcases good k l e with b|b
    · rw [unchanged k l b,show x k-x l=θ k-θ l by unfold x; rw [same k l b]; ring];ring
    rw [show y k-y l=θ k-θ l+t*(v k-v l) by unfold y; ring,
        show x k-x l=θ k-θ l-t*(v k-v l) by unfold x; ring,
        cos_add, cos_sub (θ k-θ l) (t*(v k-v l)),b]; ring
  change energy A θ ≤ energy A x at hm
  change energy A θ ≤ energy A y at hp
  have he : energy A θ=energy A y := by linarith
  have tr := trace (second (hl he))
  have eq : 0 ≤ ∑ k, ∑ l, A k l * (cos (θ k-θ l) - cos (y k-y l)^2) := by
    have id : (∑ k, ∑ l, A k l * (cos (θ k-θ l) - cos (y k-y l)^2)) =
        traceB A y + energy A y - energy A θ := by
      simp only [energy,traceB,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold b;ring
    rw [id,he]; exact le_of_le_of_eq tr (by ring)
  have ez := tsumZero _ (by
    intro k l
    rcases (ha k l).1.eq_or_lt with e|e
    · simp [← e]
    apply mul_nonpos_of_nonneg_of_nonpos e.le
    rcases good k l e with b|b
    · rw [unchanged k l b,b];norm_num
    · rw [b]; linarith [sq_nonneg (cos (y k-y l))]) eq i j
  have vi : v i=1 := by simp [v]
  have vj : v j=0 := by simp [v,r]
  have w := (mul_eq_zero.mp ez).resolve_left hij.ne'
  rw [show y i-y j=θ i-θ j+t by unfold y; rw [vi,vj];ring,cos_add,r] at w
  have sn : sin (θ i-θ j)^2=1 := by simpa [r] using sin_sq_add_cos_sq (θ i-θ j)
  norm_num [mul_pow,sn] at w
  exfalso; nlinarith
