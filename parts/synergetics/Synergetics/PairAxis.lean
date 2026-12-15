import Synergetics.WaveReflectionSharp

/-!
# Axis anchors

Fix the two individual site orbits, one of which lies on a coordinate axis.
The remaining alternatives are totally ordered by the Coxeter comparisons.
In this case quadrance is complete, and 4m rounds of global totals suffice.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy.Wave
open FCC Coxeter
open Coxeter.Frame (quadrance)

def Axial (p : FCC.Point) : Prop := ∃ s : Signed, ∃ k : ℤ, 0 ≤ k ∧ operate s p = (k,0,0)

variable {m : ℕ} {k : ℤ} {a b c d : FCC.Point}

theorem signed_of_key (e : key b = key d) : ∃ s, operate s b = d := by
  obtain ⟨s,h⟩ := (key_iff_signed ..).mp e
  exact ⟨s,site_injective ((site_operate ..).trans h)⟩

private theorem aligned_tail (h : key b = key d) (x : b.1 = d.1) :
    ∃ s, operate s (k,0,0) = (k,0,0) ∧ operate s b = d := by
  have t : (b.2.1.natAbs = d.2.1.natAbs ∧ b.2.2.natAbs = d.2.2.natAbs) ∨
      (b.2.1.natAbs = d.2.2.natAbs ∧ b.2.2.natAbs = d.2.1.natAbs) := by
    simp only [key,peak,low,mass,Prod.mk.injEq,x] at h
    generalize d.1.natAbs = a, b.2.1.natAbs = r, b.2.2.natAbs = s,
      d.2.1.natAbs = u, d.2.2.natAbs = v at h ⊢
    rcases le_total r s with i|i <;> rcases le_total u v with j|j
    · simp only [max_eq_right i,min_eq_left i,max_eq_right j,min_eq_left j] at h; omega
    · simp only [max_eq_right i,min_eq_left i,max_eq_left j,min_eq_right j] at h; omega
    · simp only [max_eq_left i,min_eq_right i,max_eq_right j,min_eq_left j] at h; omega
    · simp only [max_eq_left i,min_eq_right i,max_eq_left j,min_eq_right j] at h; omega
  have adj (u v : ℤ) (hu : u.natAbs = v.natAbs) :
      ∃ j : Bool, (if j then -u else u) = v := by
    by_cases h : u = v
    · exact ⟨false,h⟩
    · exact ⟨true,by simp only [if_true]; omega⟩
  rcases t with ⟨y,z⟩|⟨z,y⟩
  · obtain ⟨e,h₁⟩ := adj _ _ y
    obtain ⟨f,h₂⟩ := adj _ _ z
    refine ⟨toggle ![false,e,f],?_,Prod.ext x (Prod.ext h₁ h₂)⟩
    cases e <;> cases f <;> rfl
  · obtain ⟨e,h₁⟩ := adj _ _ y
    obtain ⟨f,h₂⟩ := adj _ _ z
    refine ⟨⟨Equiv.swap 1 2,![false,e,f]⟩,?_,Prod.ext x (Prod.ext h₁ h₂)⟩
    cases e <;> cases f <;> rfl

private theorem first_options (h : key b = key d) :
    d.1 = b.1 ∨ d.1 = -b.1 ∨ d.1 = b.2.1 ∨ d.1 = -b.2.1 ∨
      d.1 = b.2.2 ∨ d.1 = -b.2.2 := by
  obtain ⟨s,rfl⟩ := signed_of_key h
  change (if s.flip 0 then -site b (s.pick 0) else site b (s.pick 0)) = _ ∨ _
  simp only [operate,act]
  generalize s.pick 0 = i
  cases s.flip 0 <;> fin_cases i <;> simp [site]

private theorem decrease (hk : 0 < k) (ha : Inside m (k,0,0)) (hb : Inside m b)
    (h : key b = key d) (lt : d.1 < b.1) : Chain m (k,0,0) b (k,0,0) d := by
  have finish (q : FCC.Point) (g : Chain m (k,0,0) b (k,0,0) q) (x : q.1 = d.1) :
      Chain m (k,0,0) b (k,0,0) d := by
    have e : key q = key b := by
      rcases g.compare.matched with ⟨_,w⟩ | ⟨u,v⟩
      · exact w.symm
      · exact u.symm.trans v.symm
    obtain ⟨s,f,r⟩ := aligned_tail (k := k) (e.trans h) x
    have j := g.reframe 1 s
    rw [f,r] at j
    exact j
  have swap (s : Signed) (f : operate s (k,0,0) = (k,0,0)) (x : (operate s b).1 = b.1)
      (y : (operate s b).2.1 = d.1) : Chain m (k,0,0) b (k,0,0) d := by
    have j := Chain.diagonal ha ((inside_operate s m b).mpr hb) hk (by omega)
    have g := j.reframe s⁻¹ 1
    rw [operate_inv,show operate s⁻¹ (k,0,0) = (k,0,0) from
      (congrArg (operate s⁻¹) f.symm).trans (operate_inv ..)] at g
    exact finish (swapXY (operate s b)) g y
  rcases first_options h with z|z|z|z|z|z
  · omega
  · exact finish (flipX b) (Chain.axis ha hb hk (by omega)) z.symm
  · exact swap 1 rfl rfl z.symm
  · exact swap (toggle ![false,true,false]) rfl rfl z.symm
  · exact swap s₂ rfl rfl z.symm
  · exact swap ⟨Equiv.swap 1 2,![false,true,false]⟩ rfl rfl z.symm

theorem axial_cases (hm : 0 < m) (ha : Inside m a) (hb : Inside m b) (hd : Inside m d)
    (axis : Axial a) (u : key a = key c) (v : key b = key d) :
    PairOrbit m a b c d ∨ Chain m a b c d ∨ Chain m c d a b := by
  obtain ⟨s,k,hk,eq⟩ := axis
  obtain ⟨g,hg⟩ := signed_of_key u.symm
  let t := s*g
  have f : operate t c = (k,0,0) := by rw [show t=s*g by rfl,operate_comp,hg,eq]
  have h₁ : Inside m (k,0,0) := eq ▸ (inside_operate s m a).mpr ha
  have h₂ := (inside_operate s m b).mpr hb
  have h₃ := (inside_operate t m d).mpr hd
  have w : key (operate s b) = key (operate t d) := by rw [key_operate,key_operate,v]
  have same (r : Signed) (fix : operate r (k,0,0) = (k,0,0))
      (e : operate r (operate s b) = operate t d) : PairOrbit m a b c d := by
    apply (pair_iff_signed hm ha hb).2
    refine ⟨t⁻¹*(r*s),.inl ⟨?_,?_⟩⟩
    · rw [operate_comp,operate_comp,eq,fix,← f,operate_inv]
    · rw [operate_comp,operate_comp,e,operate_inv]
  rcases hk.eq_or_lt with z|pos
  · subst k
    obtain ⟨r,e⟩ := signed_of_key w
    exact .inl (same r (by
      have o : site (0,0,0) = fun _ => (0:ℤ) := by funext i; fin_cases i <;> rfl
      apply site_injective
      rw [site_operate,o]
      funext i
      simp [act]) e)
  rcases lt_trichotomy (operate s b).1 (operate t d).1 with l|l|l
  · have j := (decrease pos h₁ h₃ w.symm l).reframe t⁻¹ s⁻¹
    rw [← f,operate_inv,operate_inv,f,← eq,operate_inv,operate_inv] at j
    exact .inr (.inr j)
  · obtain ⟨r,h,e⟩ := aligned_tail (k := k) w l
    exact .inl (same r h e)
  · have j := (decrease pos h₁ h₂ w l).reframe s⁻¹ t⁻¹
    rw [← eq,operate_inv,operate_inv,eq,← f,operate_inv,operate_inv] at j
    exact .inr (.inl j)

theorem orbit_quadrance (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (h : PairOrbit m a b c d) : quadrance a b = quadrance c d := by
  obtain ⟨s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (pair_iff_signed hm ha hb).1 h
  · rw [Frame.quadrance_operate]
  · rw [Frame.quadrance_operate]; unfold quadrance; ring

/-- No matched pair with an axis endpoint needs the longer twist delay. -/
theorem axial_detection (hm : 0 < m) (ha : Inside m a) (hb : Inside m b)
    (hc : Inside m c) (hd : Inside m d) (ab : a ≠ b) (cd : c ≠ d)
    (axis : Axial a) (keys : Matched a b c d) :
    (PairOrbit m a b c d ↔ quadrance a b = quadrance c d) ∧
    (PairOrbit m a b c d ↔ ∀ i ≤ 4*m, deletedPair m a b i = deletedPair m c d i) := by
  have cases' : PairOrbit m a b c d ∨ Chain m a b c d ∨ Chain m c d a b := by
    rcases keys with ⟨u,v⟩|⟨u,v⟩
    · exact axial_cases hm ha hb hd axis u v
    rcases axial_cases hm ha hb hc axis u v with h|h|h
    · obtain ⟨s,g⟩ := (pair_iff_signed hm ha hb).mp h
      exact .inl ((pair_iff_signed hm ha hb).mpr ⟨s,g.symm⟩)
    · exact .inr (.inl h.right)
    · exact .inr (.inr h.left)
  refine ⟨⟨orbit_quadrance hm ha hb,fun e => ?_⟩,⟨fun o => ?_,fun hist => ?_⟩⟩
  · rcases cases' with h|h|h
    · exact h
    · exact (h.compare.farther.ne e).elim
    · exact (h.compare.farther.ne e.symm).elim
  · apply (keys.history_iff_hit ha hb hc hd ab cd _).mpr
    intro i _
    have x := o.hit ha hb i
    rw [← (crystal m).hit_symm ((mem_crystal ..).mpr ha) ((mem_crystal ..).mpr hb),
      ← (crystal m).hit_symm ((mem_crystal ..).mpr hc) ((mem_crystal ..).mpr hd)] at x
    omega
  · rcases cases' with h|h|h
    · exact h
    · obtain ⟨i,hi,ne⟩ := h.history_ne ab cd
      exact (ne (hist i hi)).elim
    · obtain ⟨i,hi,ne⟩ := h.history_ne cd ab
      exact (ne (hist i hi).symm).elim

end Synergetics.Vacancy.Wave

