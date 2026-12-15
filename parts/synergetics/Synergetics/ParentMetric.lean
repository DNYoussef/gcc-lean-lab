import Synergetics.Coxeter

/-!
# Recovering radial quadrance and the edge constraints from the unlabelled graph

The walk histories recover the signed orbit separately for every vertex.
Thus the origin-based squared lengths are known even when the origin is
absent. We use these radial data together with the edge lengths to
propagate a single rigid frame through the crystal.
-/
set_option autoImplicit false

namespace Synergetics.Coxeter
open FCC

/-- Signed coordinate permutation on the triple representation. -/
def operate (s : Signed) (p : FCC.Point) : FCC.Point :=
  (act s (site p) 0, act s (site p) 1, act s (site p) 2)

theorem site_operate (s : Signed) (p : FCC.Point) :
    site (operate s p) = act s (site p) := by
  apply Lattice.site_ext <;> rfl

theorem operate_comp (s t : Signed) (p : FCC.Point) :
    operate (s*t) p = operate s (operate t p) := by
  apply site_injective
  rw [site_operate,site_operate,site_operate,act_mul]

theorem operate_inv (s : Signed) (p : FCC.Point) : operate s⁻¹ (operate s p) = p := by
  rw [← operate_comp,inv_mul_cancel]
  rfl

theorem operate_cancel (s : Signed) (p : FCC.Point) : operate s (operate s⁻¹ p) = p := by
  rw [← operate_comp,mul_inv_cancel]
  rfl

theorem key_operate (s : Signed) (p : FCC.Point) : key (operate s p) = key p :=
  ((key_iff_signed p _).mpr ⟨s, (site_operate s p).symm⟩).symm

theorem inside_operate (s : Signed) (m : ℕ) (p : FCC.Point) :
    Inside m (operate s p) ↔ Inside m p := by
  rw [← key_valid, key_operate, key_valid]

namespace Frame

def inner (p q : FCC.Point) : ℤ :=
  p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def radial (p : FCC.Point) := inner p p

def quadrance (p q : FCC.Point) : ℤ :=
  (q.1-p.1)^2 + (q.2.1-p.2.1)^2 + (q.2.2-p.2.2)^2

theorem polar (p q : FCC.Point) : quadrance p q = radial p + radial q - 2*inner p q := by
  unfold quadrance radial inner
  ring

theorem radial_nonneg (p : FCC.Point) : 0 ≤ radial p := by
  unfold radial inner
  nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]

theorem inner_operate (s : Signed) (p q : FCC.Point) :
    inner (operate s p) (operate s q) = inner p q := by
  have repr (a b : FCC.Point) : inner a b = ∑ i, site a i * site b i := by
    rw [Fin.sum_univ_three]; rfl
  rw [repr,repr,site_operate,site_operate,← Equiv.sum_comp s.pick (fun i => site p i * site q i)]
  apply Finset.sum_congr rfl
  intro i _
  unfold act
  split <;> simp

theorem radial_operate (s : Signed) (p : FCC.Point) : radial (operate s p) = radial p :=
  inner_operate ..

theorem quadrance_operate (s : Signed) (p q : FCC.Point) :
    quadrance (operate s p) (operate s q) = quadrance p q := by
  rw [polar,polar,radial_operate,radial_operate,inner_operate]

theorem adjacent_iff {m : ℕ} {p q : FCC.Point} :
    q ∈ neighbors m p ↔ Inside m q ∧ quadrance p q = 2 := by
  rw [neighbors,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d,hd,rfl⟩,hq⟩
    refine ⟨hq,?_⟩
    rw [moves_iff_shell,Lattice.first_shell] at hd
    simp only [quadrance,shift,add_sub_cancel_left]
    exact hd
  · rintro ⟨hq,e⟩
    refine ⟨⟨(q.1-p.1,q.2.1-p.2.1,q.2.2-p.2.2),?_,?_⟩,hq⟩
    · rw [moves_iff_shell,Lattice.first_shell]
      exact e
    · simp [shift]

theorem small_step {p q : FCC.Point} (e : quadrance p q = 2) (i : Fin 3) :
    |site q i - site p i| ≤ 1 := by
  have h : site q - site p ∈ Lattice.shell 1 := (Lattice.first_shell _).mpr e
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

/-- The data needed for finite rigidity are weaker than an automorphism. -/
structure Preserves (m : ℕ) (f : FCC.Point → FCC.Point) : Prop where
  maps : ∀ p, Inside m p → Inside m (f p)
  inj : ∀ {p q}, Inside m p → Inside m q → f p = f q → p = q
  orbit : ∀ p, Inside m p → key (f p) = key p
  edges : ∀ {p q}, Inside m p → Inside m q → quadrance p q = 2 → quadrance (f p) (f q) = 2

variable {m : ℕ} {f g : FCC.Point → FCC.Point}

theorem preserves_of_action (hm : 0 < m) (hf : IsAction m f g) : Preserves m f where
  maps p hp := (hf p hp).1
  inj hp hq e := (hf _ hp).2.1.symm.trans ((congrArg g e).trans (hf _ hq).2.1)
  orbit _ hp := (history_iff_key hm (hf _ hp).1 hp).mp fun t _ => hf.preserves hp t
  edges hp hq e := (adjacent_iff.mp ((hf _ hp).2.2.mem_iff.mp
    (List.mem_map.mpr ⟨_,adjacent_iff.mpr ⟨hq,e⟩,rfl⟩))).2

theorem preserves_operate (s : Signed) : Preserves m (operate s) where
  maps p hp := (inside_operate s m p).mpr hp
  inj _ _ e := by simpa only [operate_inv] using congrArg (operate s⁻¹) e
  orbit p _ := key_operate s p
  edges _ _ e := by rw [quadrance_operate,e]

theorem Preserves.comp (hf : Preserves m f) (hg : Preserves m g) : Preserves m (f ∘ g) where
  maps _ hp := hf.maps _ (hg.maps _ hp)
  inj hp hq e := hg.inj hp hq (hf.inj (hg.maps _ hp) (hg.maps _ hq) e)
  orbit _ hp := (hf.orbit _ (hg.maps _ hp)).trans (hg.orbit _ hp)
  edges hp hq e := hf.edges (hg.maps _ hp) (hg.maps _ hq) (hg.edges hp hq e)

theorem Preserves.norm (hf : Preserves m f) {p : FCC.Point} (hp : Inside m p) :
    radial (f p) = radial p := by
  obtain ⟨s,hs⟩ := (key_iff_signed ..).mp (hf.orbit _ hp).symm
  rw [← site_operate] at hs
  rw [← site_injective hs,radial_operate]

theorem Preserves.fixed_bar (hf : Preserves m f) {p q : FCC.Point} (hp : Inside m p)
    (hq : Inside m q) (e : quadrance p q = 2) (fix : f q = q) :
    inner (f p) q = inner p q := by
  have u := hf.edges hp hq e
  rw [fix,polar,hf.norm hp] at u
  rw [polar] at e
  omega

end Frame

/-- Every signed permutation acts on the whole unlabelled crystal. -/
theorem signed_action (m : ℕ) (s : Signed) : IsAction m (operate s) (operate s⁻¹) := by
  intro p hp
  refine ⟨(inside_operate s m p).mpr hp,operate_inv s p,?_⟩
  have nodup (x : FCC.Point) : (neighbors m x).Nodup :=
    List.Nodup.filter _ (moves_distinct.map (by
      intro u v h
      simp only [shift,Prod.ext_iff] at h ⊢
      omega))
  have inj : Function.Injective (operate s) := by
    intro x y h
    simpa only [operate_inv] using congrArg (operate s⁻¹) h
  apply List.perm_ext_iff_of_nodup ((nodup _).map inj) (nodup _ ) |>.mpr
  intro q
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Frame.adjacent_iff,inside_operate,Frame.quadrance_operate]
    exact Frame.adjacent_iff.mp hx
  · intro hq
    refine ⟨operate s⁻¹ q,?_,operate_cancel s q⟩
    have e := Frame.adjacent_iff.mp hq
    rw [Frame.adjacent_iff,inside_operate,← Frame.quadrance_operate s,operate_cancel]
    exact e

end Synergetics.Coxeter
