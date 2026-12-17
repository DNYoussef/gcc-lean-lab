import Bridge.Entropy
import Discovery.Code240

/-! Recover the log partition as the exact best entropy-plus-price score,
including boundary distributions. Its slack on positive profiles is the
very same relative entropy used in the resistance theorem. -/

/-!
References. `maximum` is the Gibbs variational formula: log sum exp x is the
maximum over probability vectors w of sum w (x - log w), boundary included,
with zero-weight summands defined by continuity.
Equivalently, the convex conjugate of log-sum-exp is the negative entropy on
the probability simplex: S. Boyd and L. Vandenberghe, "Convex Optimization",
Cambridge University Press, 2004, doi:10.1017/CBO9780511804441, Example 3.25
(p. 93); checked 2026-12-16 in the authors' PDF and on the publisher page.
-/
noncomputable section
namespace Bridge.Dual
open Real Finset GK GK.EntropyMixing Bridge.Entropy

variable {I : Type*}

def value (s : Finset I) (x w : I → ℝ) := ∑ i ∈ s, w i * (x i - log (w i))
def Z (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, exp (x i)

theorem partition {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    0 < Z s x := sum_pos (fun _ _ => exp_pos _) hs

def gibbs {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (i : I) : Pos :=
  ⟨exp (x i)/Z s x, div_pos (exp_pos _) (partition hs x)⟩

theorem probability {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    ∑ i ∈ s, (gibbs hs x i).val = 1 := by
  change (∑ i ∈ s, exp (x i)/Z s x) = 1
  rw [← Finset.sum_div]
  exact div_self (partition hs x).ne'

theorem log_gibbs {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (i : I) :
    log (gibbs hs x i).val = x i - log (Z s x) := by
  rw [gibbs, log_div (exp_pos _).ne' (partition hs x).ne', log_exp]

theorem exact_gap {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) (p : I → Pos)
    (hp : ∑ i ∈ s, (p i).val = 1) :
    GK.Maslov.smoothMax 1 s x - value s x (fun i => (p i).val) =
    Observations.Flux.kl s p (gibbs hs x) := by
  have z : GK.Maslov.smoothMax 1 s x = log (Z s x) := by
    simp [GK.Maslov.smoothMax,Z]
  rw [z,sub_eq_iff_eq_add,Observations.Flux.kl,value,← sum_add_distrib]
  calc
    log (Z s x) = ∑ i ∈ s, (p i).val * log (Z s x) := by rw [← sum_mul,hp,one_mul]
    _ = _ := sum_congr rfl fun i _ => by rw [log_gibbs]; ring

theorem maximum {s : Finset I} (hs : s.Nonempty) (x : I → ℝ) :
    IsGreatest {t | ∃ w : I → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧
       value s x w = t} (GK.Maslov.smoothMax 1 s x) := by
  have hp := probability hs x
  constructor
  · refine ⟨fun i => (gibbs hs x i).val, fun i _ => (gibbs hs x i).property.le,hp,?_⟩
    have z := exact_gap hs x (gibbs hs x) hp
    symm
    apply sub_eq_zero.mp
    simpa [Observations.Flux.kl] using z
  · rintro t ⟨w,hw,m,rfl⟩
    have t (i : I) (hi : i ∈ s) :
        w i * (x i - log (w i)) ≤ w i*log (Z s x) + (gibbs hs x i).val - w i := by
      have k := entry (x i) (show (0:ℝ) ≤ 1 by norm_num) (hw i hi)
        (partition hs x) (by norm_num)
      have z := sq_nonneg (√(w i) - √((gibbs hs x i).val))
      simp only [Entropy.residual,model,reward,eta,log_one,mul_zero,one_mul,zero_add] at k
      simp only [gibbs] at z ⊢
      linarith only [k,z]
    have q := sum_le_sum t
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,m,hp] at q
    simpa [value, GK.Maslov.smoothMax,Z] using q

def ratio (p q : I → Pos) (i : I) : Pos :=
  ⟨(p i).val/(q i).val, div_pos (p i).property (q i).property⟩

theorem normalized (s : Finset I) (p q : I → Pos)
    (hp : ∑ i ∈ s, (p i).val = 1) (hq : ∑ i ∈ s, (q i).val = 1) :
    Normalized s (fun i => (q i).val) (ratio p q) := by
  refine ⟨fun i _ => (q i).property.le,hq,?_⟩
  exact (sum_congr rfl (fun i _ => mul_div_cancel₀ _ (q i).property.ne')).trans hp

theorem kl_entropy (s : Finset I) (p q : I → Pos) :
    Observations.Flux.kl s p q = entropy s (fun i => (q i).val) (ratio p q) := by
  apply sum_congr rfl
  intro i _
  simp only [ratio, log_div (p i).property.ne' (q i).property.ne', ← mul_assoc,
    mul_div_cancel₀ _ (q i).property.ne']

variable [Fintype I]

/-- Exact loss in the variational problem, bounded by the contact graph dissipation. -/
theorem contact_gap (P : I → Fin 8 → ℝ) (hu : ∀ i, Synergetics.RationalTrig.q (P i) = 1)
    (sep : ∀ i j, i ≠ j → P i ⬝ᵥ P j ≤ 1/2) (size : Fintype.card I = 240)
    (hne : (univ : Finset I).Nonempty) (x : I → ℝ) (p : I → Pos)
    (hp : ∑ i, (p i).val = 1) :
    let u := ratio p (gibbs hne x)
    3248/15 * (GK.Maslov.smoothMax 1 univ x - value univ x (fun i => (p i).val)) ≤
      (∑ i, ∑ j ∈ Observations.Contacts.neighbors P i, ((u j).val - (u i).val) *
        (log (u j).val - log (u i).val)) / 2 := by
  dsimp only
  rw [exact_gap hne x p hp, kl_entropy]
  exact Discovery.Code240.contact_entropy P hu sep size _ _ (normalized _ _ _ hp (probability hne x))

end Bridge.Dual
