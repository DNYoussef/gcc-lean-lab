import Synergetics.ParentFrame
import Synergetics.VacancyDistance

/-!
# Global rigidity of the FCC parent graph

The per-site walk histories determine the squared radius of every
vertex. After aligning six reference sites, the squared length of each
bar is a linear inner-product constraint on the unknown next vertex.
After the small cases, three independent constraints from nearer
sites determine each new vertex. At even scale, `first_root` uses two
axial anchors and the squared radius for (1,1,0). We prove every graph
automorphism is a single signed coordinate permutation on the entire
cluster and identify the resulting pair-orbit relation.

The finite crystal has a graph with a vertex at each site
and an edge for each nearest neighbor. Here rigidity concerns
automorphisms of that graph. In `global_signed_unique` the
scale must be positive. The conclusion fixes one signed
coordinate permutation on the whole vertex set. Values of
the supplied map outside the crystal play no role.

The six axial sites form a scaled cross polytope. Its signed
permutation symmetries are standard [BodiEtAl2011], pp. 7-8.
The extra step is `rigid`. After fixing the axes and the small sites,
inner products with nearer sites force successive shells to be fixed.
Thus `pair_iff_signed` uses one common symmetry for the pair.

References
[BodiEtAl2011] Richard Bodi, Katrin Herr and Michael Joswig.
Algorithms for Highly Symmetric Linear and Integer Programs.
Preprint, version 2, 2011. arxiv:1012.4941
-/

set_option autoImplicit false
namespace Synergetics.Coxeter
open FCC
namespace Frame

variable {m : ℕ} {d : ℤ} {f : FCC.Point → FCC.Point}

/-- Three lower neighbors of a point in the positive octant. Their span
has rank three because their common coordinate sum is positive. -/
private theorem three_bars {a b c : ℤ} (ha : 0 < a+b+c-2) {p : FCC.Point}
    (xy : inner p (a-1,b-1,c) = inner (a,b,c) (a-1,b-1,c))
    (xz : inner p (a-1,b,c-1) = inner (a,b,c) (a-1,b,c-1))
    (yz : inner p (a,b-1,c-1) = inner (a,b,c) (a,b-1,c-1)) :
    p = (a,b,c) := by
  obtain ⟨x,y,z⟩ := p
  simp only [inner] at xy xz yz
  have hy : y = b+(x-a) := by linarith only [xz,yz]
  have hz : z = c+(x-a) := by linarith only [xy,yz]
  -- Subtracting the bar equations gave a common coordinate error. The remaining equation forces it to
  -- vanish.
  have k : (a+b+c-2)*(x-a) = 0 := by
    rw [hy,hz] at xy
    linarith only [xy]
  have hx := (mul_eq_zero.mp k).resolve_left ha.ne'
  simp only [Prod.mk.injEq]
  omega

/-- If one coordinate vanishes, use three points of a plane perpendicular
to a large coordinate axis. This plane misses the origin. -/
private theorem plane_bars {a b : ℤ} (ha : 1 < a) {p : FCC.Point}
    (xy : inner p (a-1,b-1,0) = inner (a,b,0) (a-1,b-1,0))
    (lo : inner p (a-1,b,-1) = inner (a,b,0) (a-1,b,-1))
    (hi : inner p (a-1,b,1) = inner (a,b,0) (a-1,b,1)) :
    p = (a,b,0) := by
  obtain ⟨x,y,z⟩ := p
  simp only [inner] at xy lo hi
  have hz : z = 0 := by linarith only [lo,hi]
  have hy : y = b := by linarith only [lo,xy,hz]
  have k : (a-1)*(x-a) = 0 := by
    rw [hy,hz] at hi
    linarith only [hi]
  have hx := (mul_eq_zero.mp k).resolve_left (by omega)
  simp only [Prod.mk.injEq]
  omega

/-- At axial radius two the two positive frame sites and the squared norm fix the first off-axis site.
-/
private theorem first_root (hd : Core m 2) (hf : Preserves m f) (fix : Fixed f 2)
    (hp : Inside m (1,1,0)) : f (1,1,0) = (1,1,0) := by
  have x := hf.fixed_bar hp (core_inside hd 0 (.inl rfl)) (by decide) (fix 0 _ (.inl rfl))
  have y := hf.fixed_bar hp (core_inside hd 1 (.inl rfl)) (by decide) (fix 1 _ (.inl rfl))
  have h := hf.norm hp
  generalize f (1,1,0) = p at x y h ⊢
  obtain ⟨a,b,c⟩ := p
  change inner (a,b,c) (2,0,0) = inner (1,1,0) (2,0,0) at x
  change inner (a,b,c) (0,2,0) = inner (1,1,0) (0,2,0) at y
  simp only [inner,radial] at x y h
  have ha : a = 1 := by linarith only [x]
  have hb : b = 1 := by linarith only [y]
  have hc : c = 0 := by rw [ha,hb] at h; nlinarith
  exact Prod.ext ha (Prod.ext hb hc)

/-- Check the origin, the first axis point and the first off-axis point in the ordered chamber. -/
private theorem small_vertex (hd : Core m d) (hf : Preserves m f) (fix : Fixed f d)
    {a b : ℤ} (ha : a ≤ 1) (hb : b ≤ a) (hz : 0 ≤ b) (hp : Inside m (a,b,0)) :
    f (a,b,0) = (a,b,0) := by
  have cases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e := congrArg Prod.fst (hf.orbit _ hp)
    simp only [key,peak,Int.natAbs_zero,max_self] at e
    simp only [Prod.ext_iff]
    omega
  · have h : d = 1 := by
      have : 1 = m % 2 := hp.2.2
      unfold Core at hd
      omega
    subst d
    exact fix 0 _ (.inl rfl)
  · have h : d = 2 := by
      have : 0 = m % 2 := hp.2.2
      unfold Core at hd
      omega
    subst d
    exact first_root hd hf fix hp

/-- Rigidity step in the closed Coxeter chamber. -/
private theorem chamber_step (hd : Core m d) (hf : Preserves m f) (fix : Fixed f d)
    {a b c : ℤ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c)
    (hp : Inside m (a,b,c))
    (ih : ∀ q, Inside m q → radial q < radial (a,b,c) → f q = q) :
    f (a,b,c) = (a,b,c) := by
  have bar (q : FCC.Point) (hq : Inside m q) (lt : radial q < radial (a,b,c))
      (e : quadrance (a,b,c) q = 2) :
      inner (f (a,b,c)) q = inner (a,b,c) q := hf.fixed_bar hp hq e (ih q hq lt)
  -- When c is zero and a exceeds one, use one anchor in the plane
  -- and two on opposite sides. The small sites have their own proof.
  by_cases cz : c = 0
  · subst c
    by_cases small : a ≤ 1
    · exact small_vertex hd hf fix small ha hb hp
    apply plane_bars (by omega)
    all_goals
      apply bar
      · simp only [Inside,peak,mass,Nat.max_le] at hp ⊢
        omega
      · simp only [radial,inner]
        nlinarith
      · unfold quadrance
        ring
  · apply three_bars (by omega)
    all_goals
      apply bar
      · simp only [Inside,peak,mass,Nat.max_le] at hp ⊢
        omega
      · simp only [radial,inner]
        linarith [show 1 ≤ c by omega]
      · unfold quadrance
        ring

/-- Transport a vertex and its lower neighbors to the closed chamber,
then use the three-bar rigidity step. -/
private theorem shell_step (hd : Core m d) (hf : Preserves m f) (fix : Fixed f d)
    (p : FCC.Point) (hp : Inside m p)
    (ih : ∀ q, Inside m q → radial q < radial p → f q = q) : f p = p := by
  -- Conjugate into the ordered chamber so the smaller-radius hypothesis applies in these coordinates.
  obtain ⟨s,h⟩ := chamber_exists (site p)
  let F := operate s ∘ f ∘ operate s⁻¹
  have keep : Preserves m F :=
    (preserves_operate s).comp (hf.comp (preserves_operate s⁻¹))
  have ref : Fixed F d := by simpa only [inv_inv] using fix.conj s⁻¹
  have near (q : FCC.Point) (hq : Inside m q) (lt : radial q < radial (operate s p)) :
      F q = q := by
    rw [radial_operate] at lt
    change operate s (f (operate s⁻¹ q)) = q
    rw [ih _ ((inside_operate _ _ _).mpr hq) (by rw [radial_operate]; exact lt),operate_cancel]
  have ba : (operate s p).2.1 ≤ (operate s p).1 := h.1 (by decide : (0:Fin 3) ≤ 1)
  have cb : (operate s p).2.2 ≤ (operate s p).2.1 := h.1 (by decide : (1:Fin 3) ≤ 2)
  have pos : 0 ≤ (operate s p).2.2 := h.2 2
  have fixed : F (operate s p) = operate s p :=
    chamber_step hd keep ref ba cb pos ((inside_operate s m p).mpr hp) near
  simpa only [F,Function.comp_apply,operate_inv] using congrArg (operate s⁻¹) fixed

/-- A preserving map fixing the six frame sites fixes every site, by induction on squared radius. -/
theorem rigid (hd : Core m d) (hf : Preserves m f) (fix : Fixed f d)
    (p : FCC.Point) (hp : Inside m p) : f p = p := by
  suffices aux : ∀ n : ℕ, ∀ q, Inside m q → (radial q).toNat = n → f q = q from
    aux _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq eq
    apply shell_step hd hf fix q hq
    intro r hr lt
    have := radial_nonneg r
    exact ih (radial r).toNat (by omega) r hr rfl

/-- The recovered map is determined by its values on the positive axes. -/
theorem faithful (hd : Core m d) (s t : Signed)
    (e : ∀ i : Fin 3, act s (site (axis i d)) = act t (site (axis i d))) :
    s = t := by
  have nz : d ≠ 0 := by unfold Core at hd; omega
  -- Test on each positive frame site to recover the coordinate picked in each row.
  have pe : s.pick = t.pick := by
    apply Equiv.ext
    intro j
    have h := congrFun (e (s.pick j)) j
    simp only [act,site_axis,if_pos rfl] at h
    by_contra ne
    cases a : s.flip j <;> cases b : t.flip j <;> simp [a,b, Ne.symm ne, nz] at h
  apply Signed.ext pe
  funext j
  have h := congrFun (e (t.pick j)) j
  simp only [act,site_axis,pe,if_pos rfl] at h
  cases a : s.flip j <;> cases b : t.flip j <;> simp [a,b] at h ⊢ <;> omega

end Frame

/-- A single element of the order-48 group works simultaneously at all
vertices. This is stronger than equality of the vertex orbit partitions. -/
theorem global_signed {m : ℕ} (hm : 0 < m) {f g : FCC.Point → FCC.Point} (hf : IsAction m f g) :
    ∃ s : Signed, ∀ p, Inside m p → act s (site p) = site (f p) := by
  have preserve := Frame.preserves_of_action hm hf
  obtain ⟨d,hd⟩ := Frame.core_exists hm
  -- Remove the frame action, apply shell induction, then restore the signed permutation.
  obtain ⟨s,fix⟩ := Frame.axes_rigid hd preserve
  refine ⟨s,fun p hp => ?_⟩
  have e := Frame.rigid hd ((Frame.preserves_operate s⁻¹).comp preserve) fix p hp
  have j : operate s p = f p := by
    simpa only [Function.comp_apply,operate_cancel] using congrArg (operate s) e.symm
  rw [← site_operate,j]

/-- The action on the positive frame sites determines the signed permutation uniquely. -/
theorem global_signed_unique {m : ℕ} (hm : 0 < m) {f g : FCC.Point → FCC.Point}
    (hf : IsAction m f g) : ∃! s : Signed, ∀ p, Inside m p → act s (site p) = site (f p) := by
  obtain ⟨s,hs⟩ := global_signed hm hf
  obtain ⟨d,hd⟩ := Frame.core_exists hm
  refine ⟨s,hs,fun t ht => Frame.faithful hd t s (fun i => ?_)⟩
  have a := Frame.core_inside hd i (.inl rfl)
  exact (ht _ a).trans (hs _ a).symm

/-- Unordered pairs are classified using the same signed permutation on
both endpoints, with a possible interchange. -/
theorem pair_iff_signed {m : ℕ} (hm : 0 < m) {a b c d : FCC.Point}
    (ha : Inside m a) (hb : Inside m b) :
    Vacancy.PairOrbit m a b c d ↔ ∃ s : Signed,
      ((operate s a = c ∧ operate s b = d) ∨ (operate s a = d ∧ operate s b = c)) := by
  constructor
  · rintro ⟨f,g,hf,_,e⟩
    obtain ⟨s,hs⟩ := global_signed hm hf
    have atP {p : FCC.Point} (hp : Inside m p) : operate s p = f p :=
      site_injective ((site_operate s p).trans (hs p hp))
    refine ⟨s,?_⟩
    rw [atP ha,atP hb]
    exact e
  · rintro ⟨s,e⟩
    exact ⟨operate s,operate s⁻¹,signed_action m s,
      (by simpa only [inv_inv] using signed_action m s⁻¹),e⟩

end Synergetics.Coxeter
