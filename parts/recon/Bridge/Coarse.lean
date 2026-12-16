import Bridge.Carrier
import Bridge.Resolution

/-! A local collision need not be a global ambiguity. A single arbitrary
deterministic recoding of all off-diagonal entries is used throughout.
The change at 2 and 13 is intrinsic to the two-step contact counts. -/
noncomputable section
namespace Bridge.Coarse
open Bridge.Carrier Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset

variable {I T : Type*} [Fintype I]
abbrev Code (I : Type*) := I → Fin 8 → ℝ

def agrees (f : ℕ → T) (P Q : Code I) :=
  ∀ i j, i ≠ j → f (common P i j) = f (common Q i j)

def completeAt (P : Code I) (f : ℕ → T) :=
  ∀ Q : Code I, admissible Q → agrees f P Q → Carrier.gram P = Carrier.gram Q

def edge (P : Code I) (t : ℝ) (extra : Prop) (i j : I) :=
  P i ⬝ᵥ P j = t ∨ (P i ⬝ᵥ P j = -1 ∧ extra)

variable {P Q : Code I} (hp : admissible P) (hq : admissible Q)
  (size : Fintype.card I = 240)

include hp in
omit [Fintype I] in
theorem opposite (i j : I) : P i ⬝ᵥ P j = -1 ↔ P j = -P i := by
  have self (k : I) : P k ⬝ᵥ P k = 1 := hp.1 k
  constructor
  · intro r
    apply eq_neg_of_add_eq_zero_left
    apply (q_zero _).mp
    rw [q,add_dotProduct,dotProduct_add,dotProduct_add,self,self,dotProduct_comm (P j) (P i),r]
    norm_num
  · intro e
    rw [e,dotProduct_neg,self]

include hp size in
theorem positive_meeting (i j : I) (ne : i ≠ j) (bad : P j ≠ -P i) :
    ∃ k, P i ⬝ᵥ P k = 1/2 ∧ P j ⬝ᵥ P k = 1/2 := by
  have pos : 0 < common P i j := by
    rcases table P hp.1 hp.2 size i j ne with z|z|z|z
    · exact (bad ((opposite hp i j).mp z.1)).elim
    all_goals rw [z.2]; decide
  obtain ⟨k,hk⟩ := card_pos.mp pos
  exact ⟨k,(mem_filter.mp hk).2⟩

include hp size in
theorem antipode_criterion {t : ℝ} (ht : t = 1/2 ∨ t = -1/2)
    (extra : Prop) (i j : I) (ne : i ≠ j) :
    P j = -P i ↔ ¬ ∃ k, edge P t extra i k ∧ edge P t extra j k := by
  constructor
  · rintro e ⟨k,hi,hj⟩
    unfold edge at hi hj
    rw [e,neg_dotProduct] at hj
    rcases ht with rfl|rfl <;> rcases hi with a|⟨a,_⟩ <;>
      rcases hj with b|⟨b,_⟩ <;> linarith
  · intro no
    by_contra bad
    obtain ⟨k,ik,jk⟩ := positive_meeting hp size i j ne bad
    apply no
    rcases ht with rfl|rfl
    · exact ⟨k,.inl ik,.inl jk⟩
    · obtain ⟨l,hl⟩ := optimal_antipodal P hp.1 hp.2 size k
      exact ⟨l,.inl (by rw [← hl,dotProduct_neg,ik];ring),
        .inl (by rw [← hl,dotProduct_neg,jk];ring)⟩

include hp hq size in
theorem recover_level {t : ℝ} (ht : t = 1/2 ∨ t = -1/2) {extra : Prop}
    (same : ∀ i j, edge P t extra i j ↔ edge Q t extra i j) :
    (∀ i j, P j = -P i ↔ Q j = -Q i) ∧
    (∀ i j, P i ⬝ᵥ P j = t ↔ Q i ⬝ᵥ Q j = t) := by
  have flip (i j : I) : P j = -P i ↔ Q j = -Q i := by
    by_cases ij : i = j
    · subst j
      have p : P i ⬝ᵥ P i = 1 := hp.1 i
      have q' : Q i ⬝ᵥ Q i = 1 := hq.1 i
      norm_num [← opposite hp,← opposite hq,p,q']
    rw [antipode_criterion hp size ht extra i j ij,antipode_criterion hq size ht extra i j ij]
    simp only [same]
  refine ⟨flip,fun i j => ?_⟩
  have op : P i ⬝ᵥ P j = -1 ↔ Q i ⬝ᵥ Q j = -1 := by
    rw [opposite hp,opposite hq,flip]
  by_cases a : P i ⬝ᵥ P j = -1
  · rcases ht with rfl|rfl <;> norm_num [a,op.mp a]
  simpa only [edge,iff_false_intro a,iff_false_intro (mt op.mpr a),false_and,or_false]
    using same i j

include hp hq size in
theorem restore {t : ℝ} (ht : t = 1/2 ∨ t = -1/2) {extra : Prop}
    (same : ∀ i j, edge P t extra i j ↔ edge Q t extra i j) : Carrier.gram P = Carrier.gram Q := by
  obtain ⟨flip,level⟩ := recover_level hp hq size ht same
  have pos (i j : I) : P i ⬝ᵥ P j = 1/2 ↔ Q i ⬝ᵥ Q j = 1/2 := by
    rcases ht with rfl|rfl
    · exact level i j
    · obtain ⟨k,hk⟩ := optimal_antipodal P hp.1 hp.2 size i
      have z := level k j
      rw [← hk, (flip i k).mp hk.symm,neg_dotProduct,neg_dotProduct] at z
      constructor <;> intro h
      · have w := z.mp (by linarith)
        linarith
      · have w := z.mpr (by linarith)
        linarith
  have counts (i j : I) : common P i j = common Q i j := by
    unfold common
    congr 1
    ext k
    simp only [mem_filter,pos]
  funext i j
  by_cases ij : i = j
  · subst j
    exact (hp.1 i).trans (hq.1 i).symm
  have e := counts i j
  unfold Carrier.gram
  rcases table P hp.1 hp.2 size i j ij with h|h|h|h <;>
    rcases table Q hq.1 hq.2 size i j ij with k|k|k|k <;>
    first | exact h.1.trans k.1.symm | (rw [h.2,k.2] at e; contradiction)

include hp size in
theorem selected (f : ℕ → T) (sep : f 1 ≠ f 27) {t : ℝ} {b : ℕ}
    (choose : (t = 1/2 ∧ b = 27) ∨ (t = -1/2 ∧ b = 1))
    (nz : f 12 ≠ f b) (i j : I) :
    edge P t (f 0 = f b) i j ↔ i ≠ j ∧ f (common P i j) = f b := by
  by_cases ij : i = j
  · subst j
    have e : P i ⬝ᵥ P i = 1 := hp.1 i
    rcases choose with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num [edge,e]
  rw [and_iff_right ij]
  rcases table P hp.1 hp.2 size i j ij with h|h|h|h <;>
    rw [edge,h.1,h.2] <;>
    rcases choose with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [nz,sep,Ne.symm sep]

include hp size in
theorem sufficient (f : ℕ → T) (sep : f 1 ≠ f 27) : completeAt P f := by
  classical
  intro Q hq eq
  obtain ⟨t,b,choose,nz⟩ :
      ∃ (t : ℝ) (b : ℕ), ((t = 1/2 ∧ b = 27) ∨ (t = -1/2 ∧ b = 1)) ∧ f 12 ≠ f b := by
    by_cases e : f 12 = f 27
    · exact ⟨-1/2,1,.inr ⟨rfl,rfl⟩,fun h => sep (h.symm.trans e)⟩
    · exact ⟨1/2,27,.inl ⟨rfl,rfl⟩,e⟩
  exact restore hp hq size (Or.imp And.left And.left choose) (extra := f 0 = f b)
    (fun i j => by
      rw [selected hp size f sep choose nz,selected hq size f sep choose nz]
      by_cases e : i = j
      · simp [e]
      rw [eq i j e])

include hp hq size in
theorem blind (f : ℕ → T) (loss : f 1 = f 27)
    (squares : ∀ i j, (P i ⬝ᵥ P j)^2 = (Q i ⬝ᵥ Q j)^2) : agrees f P Q := by
  intro i j ij
  have e := squares i j
  rcases table P hp.1 hp.2 size i j ij with a|a|a|a <;>
    rcases table Q hq.1 hq.2 size i j ij with b|b|b|b <;>
    rw [a.1,b.1] at e <;> (try norm_num at e) <;> norm_num [a.2,b.2,loss]

include hp size in
theorem swap_failure (f : ℕ → T) (loss : f 1 = f 27) :
    ∃ σ : Equiv.Perm I, admissible (P ∘ σ) ∧ agrees f P (P ∘ σ) ∧
      Carrier.gram P ≠ Carrier.gram (P ∘ σ) := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨j,hj⟩ := optimal_antipodal P hp.1 hp.2 size i
  let σ := Equiv.swap i j
  have ok : admissible (P ∘ σ) :=
    ⟨fun x => hp.1 (σ x),fun x y xy => hp.2 _ _ (σ.injective.ne xy)⟩
  refine ⟨σ,ok,blind hp ok size f loss ?_,?_⟩
  · have signs (a : I) : (P ∘ σ) a = P a ∨ (P ∘ σ) a = -P a := by
      by_cases ai : a = i
      · subst a
        exact Or.inr (by simp [σ,hj])
      by_cases aj : a = j
      · subst a
        exact Or.inr (by simp [σ,← hj])
      exact Or.inl (by simp [σ,Equiv.swap_apply_of_ne_of_ne ai aj])
    intro x y
    rcases signs x with a|a <;> rcases signs y with b|b <;>
      rw [a,b] <;> simp [dotProduct_neg,neg_dotProduct]
  · have cnt := (optimal_distribution P hp.1 hp.2 size i).2.2.2
    unfold Kissing.multiplicity at cnt
    obtain ⟨k,hk⟩ := card_pos.mp (cnt ▸ (by decide : 0 < 56) :
      0 < (univ.filter fun k => P i ⬝ᵥ P k = 1/2).card)
    have v := (mem_filter.mp hk).2
    have u : P i ⬝ᵥ P i = 1 := hp.1 i
    have ki : k ≠ i := fun e => by rw [e,u] at v; norm_num at v
    have kj : k ≠ j := fun e => by rw [e,← hj,dotProduct_neg,u] at v; norm_num at v
    intro equal
    have z := congrFun (congrFun equal i) k
    norm_num [Carrier.gram,σ,Equiv.swap_apply_of_ne_of_ne ki kj,← hj,neg_dotProduct,v] at z

include hp size

/-- An arbitrary fixed recoding is sufficient exactly when the signed half
angles still have distinct codes. Nothing is required of the other two. -/
theorem classification (f : ℕ → T) : completeAt P f ↔ f 1 ≠ f 27 := by
  refine ⟨fun ok e => ?_, sufficient hp size f⟩
  obtain ⟨σ,adm,agree,bad⟩ := swap_failure hp size f e
  exact bad (ok (P ∘ σ) adm agree)

theorem modulus (m : ℕ) : completeAt P (fun n => n % m) ↔ ¬ m ∣ 26 := by
  rw [classification hp size]
  exact not_congr (Nat.modEq_iff_dvd' (n := m) (by decide : 1 ≤ 27))

theorem good_primes {p : ℕ} (pp : p.Prime) :
    completeAt P (fun n => n % p) ↔ p ≠ 2 ∧ p ≠ 13 := by
  rw [modulus hp size,show 26 = 2*13 by rfl,pp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 13),not_or]

theorem valuations {p : ℕ} (pp : p.Prime) :
    completeAt P (padicValNat p) ↔ p = 3 := by
  rw [classification hp size,padicValNat.one]
  constructor
  · intro diff
    by_contra ne
    have bad : ¬ p ∣ 3 := mt (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)).mp ne
    have miss : ¬ p ∣ 27 := by
      rw [show 27 = 3*3*3 by rfl,pp.dvd_mul,pp.dvd_mul]
      simp [bad]
    exact diff (padicValNat.eq_zero_of_not_dvd miss).symm
  · rintro rfl
    letI : Fact (Nat.Prime 3) := ⟨pp⟩
    rw [show 27 = 3^3 by rfl,padicValNat.prime_pow]
    decide

theorem one_bit : completeAt P (fun n => decide (3 ∣ n)) := by
  rw [classification hp size]
  decide

theorem from_probes [DecidableEq I] (f : ℝ → T) {t : ℝ} (ht : 1 < t) :
    (∀ Q : Code I, admissible Q →
      (∀ i j, i ≠ j → f (Bridge.Resolution.calibrated P i j t) =
        f (Bridge.Resolution.calibrated Q i j t)) → Carrier.gram P = Carrier.gram Q)
      ↔ f 1 ≠ f 27 := by
  have cal (R : Code I) (hr : admissible R) (i j : I) :
      Bridge.Resolution.calibrated R i j t = (common R i j : ℝ) := by
    rw [Bridge.Resolution.calibrated,Geometry.contact_score R hr.1 hr.2 size i j ht,
      mul_div_cancel_right₀ _ (Real.log_pos ht).ne']
  have z := classification hp size (fun n => f (n : ℝ))
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at z
  rw [← z]
  exact ⟨fun h Q hq' e => h Q hq' (fun i j ne => by rw [cal P hp,cal Q hq']; exact e i j ne),
    fun h Q hq' e => h Q hq' (fun i j ne => by simpa only [cal P hp,cal Q hq'] using e i j ne)⟩

end Bridge.Coarse
