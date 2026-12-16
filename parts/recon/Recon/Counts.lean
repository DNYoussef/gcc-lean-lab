import Recon.Signed
import Bridge.Equivalence
import Bridge.Arithmetic
noncomputable section
namespace Recon
open Finset Bridge.Probes
variable {I T : Type*} [Fintype I]
def rows (G : Gram I) (i : I) := univ.filter fun j => G i j = 1
def count (G : Gram I) (i j : I) := (univ.filter fun k => G i k = 1 ∧ G j k = 1).card
def hasTable (G : Gram I) (v : ℝ → ℕ) :=
  ∀ i j, i ≠ j → count G i j = v (G i j)
def regular (G : Gram I) (r : ℕ) := ∀ i, (rows G i).card = r
def complete (G : Gram I) (d : ℝ) (v : ℝ → ℕ) (r : ℕ)
    (readout : Gram I → I → I → T) :=
  ∀ H, Signed H d → hasTable H v → regular H r →
    (∀ i j, i ≠ j → readout G i j = readout H i j) → G = H
variable {G H : Gram I} {d : ℝ} {v : ℝ → ℕ} {r : ℕ}

theorem perm_count (G : Gram I) (σ : Equiv.Perm I) (i j : I) :
    count (permute G σ) i j = count G (σ i) (σ j) := by
  apply card_bij (fun k _ => σ k)
  · intro k hk; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ e => σ.injective e
  · intro k hk; exact ⟨σ.symm k,by simpa [permute] using hk,σ.apply_symm_apply _⟩

theorem perm_regular (reg : regular G r) (σ : Equiv.Perm I) : regular (permute G σ) r := by
  intro i
  rw [← reg (σ i)]
  unfold rows
  apply card_bij (fun k _ => σ k)
  · intro k hk; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · exact fun _ _ _ _ e => σ.injective e
  · intro k hk; exact ⟨σ.symm k,by simpa [permute] using hk,σ.apply_symm_apply _⟩

theorem sensor (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (R : Gram I → I → I → T) (f : ℝ → T)
    (factor : ∀ H, Signed H d → hasTable H v → regular H r →
      ∀ i j, i ≠ j → R H i j = f (H i j)) :
    complete G d v r R ↔ f 1 ≠ f (-1) := by
  constructor
  · intro ok loss
    obtain ⟨σ,s,bad⟩ := obstruction g f loss
    have pt : hasTable (permute G σ) v := fun i j ne =>
      (perm_count G σ i j).trans (tab _ _ (σ.injective.ne ne))
    apply bad
    apply ok _ (relabel g σ) pt (perm_regular reg σ)
    intro i j ne
    rw [factor G g tab reg i j ne,factor _ (relabel g σ) pt (perm_regular reg σ) i j ne,s i j ne]
  intro sep H h u b same
  apply restore g h f sep
  intro i j ne
  rw [← factor G g tab reg i j ne,← factor H h u b i j ne,same i j ne]

theorem recoding (g : Signed G d) (tab : hasTable G v) (reg : regular G r) (f : ℕ → T) :
    complete G d v r (fun A i j => f (count A i j)) ↔ f (v 1) ≠ f (v (-1)) :=
  sensor g tab reg _ (fun x => f (v x)) (fun _ _ t _ i j ne => congrArg f (t i j ne))

theorem modulus (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (le : v (-1) ≤ v 1) (m : ℕ) :
    complete G d v r (fun A i j => count A i j % m) ↔ ¬ m ∣ v 1 - v (-1) := by
  rw [recoding g tab reg (fun n => n % m),ne_comm]
  exact not_congr (Nat.modEq_iff_dvd' le)

variable [DecidableEq I]
theorem shared_count (g : Signed G d) (i j : I) :
    shared (rows G) i j = count G i j := by
  unfold shared count
  congr 1
  ext k
  simp [rows,g.sym k i,g.sym k j]

def experiment (G : Gram I) (r : ℕ) (q : ℝ) (i j : I) :=
  interaction (rows G) i j (r*q) (r*(q^2-1)) / Real.log q

theorem measurement (g : Signed G d) (reg : regular G r) (hr : 0 < r)
    {q : ℝ} (hq : 1 < q) (i j : I) : experiment G r q i j = count G i j := by
  rw [experiment,programmed _ hr reg i j hq,shared_count g,mul_div_cancel_right₀ _
    (Real.log_pos hq).ne']

theorem measured (g : Signed G d) (tab : hasTable G v) (reg : regular G r)
    (hr : 0 < r) {q : ℝ} (hq : 1 < q) (f : ℝ → T) :
    complete G d v r (fun A i j => f (experiment A r q i j)) ↔
      f (v 1) ≠ f (v (-1)) :=
  sensor g tab reg _ (fun x => f (v x)) (fun H h t b i j ne => by
    rw [measurement h b hr hq,t i j ne])

end Recon
