import Recon.Transfer
import Bridge.Tiny

noncomputable section
namespace Recon.Eight
open Bridge.Carrier Bridge.Coarse Synergetics.RationalTrig.Kissing Observations.Contacts
variable {I : Type*} [Fintype I] {P : I → Fin 8 → ℝ} (hp : admissible P)
  (size : Fintype.card I = 240)
def scale (P : I → Fin 8 → ℝ) : Gram I := fun i j => 2*(P i ⬝ᵥ P j)
def table8 (x : ℝ) : ℕ :=
  if x = 1 then 27 else if x = -1 then 1 else if x = 0 then 12 else 0

theorem c (P : I → Fin 8 → ℝ) (i j : I) : count (scale P) i j = common P i j := by
  unfold count common
  congr 1
  ext k
  have h (v : ℝ) : 2*v = 1 ↔ v = 1/2 := by constructor <;> intro e <;> linarith
  simp only [Finset.mem_filter,scale,h]

include hp size
theorem code : Signed (scale P) 2 := by
  refine ⟨by norm_num,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h : P i ⬝ᵥ P i = 1 := hp.1 i
    rw [scale,h,mul_one]
  · intro i j; rw [scale,scale,dotProduct_comm]
  · intro i j ne
    rcases optimal_angles P hp.1 hp.2 size i j ne with z|z|z|z <;> norm_num [scale,z]
  · intro i
    obtain ⟨j,e⟩ := optimal_antipodal P hp.1 hp.2 size i
    exact ⟨j,fun k => by rw [scale,scale,← e,neg_dotProduct,mul_neg]⟩
  · intro i j ne bad
    obtain ⟨k,u,v⟩ := positive_meeting hp size i j ne (fun z =>
      bad (by rw [scale,(Bridge.Coarse.opposite hp i j).mpr z];norm_num))
    exact ⟨k,by norm_num [scale,u,v]⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have t := (optimal_distribution P hp.1 hp.2 size i).2.2.2
  unfold Synergetics.RationalTrig.Kissing.multiplicity at t
  obtain ⟨j,h⟩ := Finset.card_pos.mp (show 0 < (neighbors P i).card by change 0 < Synergetics.RationalTrig.Kissing.multiplicity P i (1/2); rw [show Synergetics.RationalTrig.Kissing.multiplicity P i (1/2) = 56 from t];decide)
  exact ⟨i,j,by rw [scale,(Finset.mem_filter.mp h).2]; norm_num⟩

theorem counts : hasTable (scale P) table8 := by
  intro i j ne
  rw [c]
  rcases table P hp.1 hp.2 size i j ne with h|h|h|h <;> norm_num [table8,scale,h.1,h.2]

theorem deg : regular (scale P) 56 := by
  intro i
  have e : rows (scale P) i = neighbors P i := by
    ext j
    simp only [rows,neighbors,Finset.mem_filter,Finset.mem_univ,true_and,scale]
    constructor <;> intro a <;> linarith
  rw [e]
  exact (optimal_distribution P hp.1 hp.2 size i).2.2.2

theorem recover {T : Type*} (f : ℕ → T) :
    complete (scale P) 2 table8 56 (fun G i j => f (count G i j)) ↔ f 27 ≠ f 1 := by
  rw [recoding (code hp size) (counts hp size) (deg hp size) f]
  norm_num [table8]

end Recon.Eight
