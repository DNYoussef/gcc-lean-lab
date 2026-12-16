import Kur.Sync
import Kur.Fine
import Kur.Log
namespace Kur
open Real Finset
variable {n q : ℕ}
theorem sync708 {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hc : Around θ 0.00005) (hd : Dense A 0.708) : Sync θ := by
  obtain ⟨a,u,rfl,c,z,w⟩ := hc
  exact common ha hd (by norm_num) (Fine.narrow ha hs h c z w hd)

theorem sync692 {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : Sync (a+u) :=
  common ha hd (by norm_num) (balanced hn ha hs h hc hu hx upper lower hd)

theorem sync686 {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.00005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.686) : Sync (a+u) :=
  common ha hd (by norm_num) (Fine.balanced hn ha hs h hc hu hx upper lower hd)

theorem dense_mono {A : Mat n} {μ r : ℝ} (h : Dense A μ) (le : r ≤ μ) : Dense A r :=
  fun i => (mul_le_mul_of_nonneg_right le (by positivity)).trans (h i)

theorem remaining {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n)
    (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hd : Dense A μ) (hm : 0.708 ≤ μ) (ns : ¬Sync θ) :
    (¬ Around θ 0.00005) ∧ (0.712 ≤ μ → ¬ Around θ 0.005) ∧
    ∀ q : ℕ, 2 ≤ q → q ≠ 4 → ∀ (z : Fin n → Fin q) (o : ℝ),
      μ - 0.683877 < (imbalance z / n)^2 + 24*(cost θ z o / n) := by
  refine ⟨fun a => ns (sync708 ha hs h a (dense_mono hd hm)),
    fun hh a => ns (sync712 ha hs h a (dense_mono hd hh)),?_⟩
  intro q hq ne z o
  linarith [exclusion hn ha hd h z o hq ne]
end Kur
