import Synergetics.ParentMetric

/-!
# A six-vertex frame for either parity

At positive scale the six axial reference sites form one orbit under
signed permutations. Opposite points can be distinguished from those
on different axes. This lets us recover the signs and the permutation
from the images of the three positive reference sites.

At positive scale take the six axial vertices with coordinate
magnitude one at odd scale and two at even scale. At odd scale use adjacency. At
even scale ask instead for a shared neighbor. In either case
the resulting graph on distinct vertices is an octahedron.

Its symmetries are the signed permutations, as for the regular
cross polytope in [BodiEtAl2011], p. 7. In `axes_rigid` the map
preserves site keys and edges and is injective on the crystal.
Undoing one signed permutation makes it fix all six vertices.
This gives a reference frame for the rest of the crystal.

References
[BodiEtAl2011] Richard Bodi, Katrin Herr and Michael Joswig.
Algorithms for Highly Symmetric Linear and Integer Programs.
Preprint, version 2, 2011. arxiv:1012.4941
-/
set_option autoImplicit false

namespace Synergetics.Coxeter.Frame
open FCC

/-- Place an integer at one coordinate of a triple and set the others to zero. -/
def axis (i : Fin 3) (r : ℤ) : FCC.Point :=
  (if 0 = i then r else 0,if 1 = i then r else 0,if 2 = i then r else 0)

/-- Read r on the selected axis and zero elsewhere. -/
theorem site_axis (i : Fin 3) (r : ℤ) (j : Fin 3) :
    site (axis i r) j = if j = i then r else 0 := by
  fin_cases j <;> rfl

/-- A signed permutation changes the axis index and may reverse the coordinate. -/
theorem axis_operate (s : Signed) (i : Fin 3) (r : ℤ) :
    operate s (axis i r) = axis (s.pick.symm i) (if s.flip (s.pick.symm i) then -r else r) := by
  apply site_injective
  rw [site_operate]
  funext j
  simp only [act, site_axis, Equiv.apply_eq_iff_eq_symm_apply]
  by_cases e : j = s.pick.symm i
  · simp only [e,if_true]
  · simp [e]

/-- Choose the positive radius of the six reference sites according to the scale parity. -/
def Core (m : ℕ) (d : ℤ) : Prop :=
  0 < m ∧ ((d = 1 ∧ m % 2 = 1) ∨ (d = 2 ∧ m % 2 = 0))

/-- Allow either sign of a chosen radius. -/
def Supported (d r : ℤ) : Prop := r = d ∨ r = -d

/-- Fix each axial point at signed offsets d and -d. There are six distinct
points when d is nonzero. -/
def Fixed (f : FCC.Point → FCC.Point) (d : ℤ) : Prop :=
  ∀ i r, Supported d r → f (axis i r) = axis i r

variable {m : ℕ} {d r u v : ℤ} {i j : Fin 3} {f : FCC.Point → FCC.Point}

/-- At every positive scale there is a reference radius. -/
theorem core_exists (hm : 0 < m) : ∃ d, Core m d := by
  by_cases h : m%2 = 1
  · exact ⟨1,hm,.inl ⟨rfl,h⟩⟩
  · exact ⟨2,hm,.inr ⟨rfl,by omega⟩⟩

/-- Each signed axial point at the chosen radius belongs to the crystal. -/
theorem core_inside (hd : Core m d) (i : Fin 3) (hr : Supported d r) : Inside m (axis i r) := by
  have e : r.natAbs ≤ 2*m ∧ r.natAbs ≤ 3*m ∧ r.natAbs % 2 = m % 2 := by
    unfold Core at hd
    unfold Supported at hr
    omega
  fin_cases i <;> simp [Inside,axis,peak,mass,e.1,e.2.1,e.2.2]

/-- The key condition sends each reference site to another reference site. -/
private theorem axis_rep (hd : Core m d) (hf : Preserves m f) (i : Fin 3) (hr : Supported d r) :
    ∃ j v, Supported d v ∧ f (axis i r) = axis j v := by
  obtain ⟨s,hs⟩ := (key_iff_signed ..).mp (hf.orbit _ (core_inside hd i hr)).symm
  rw [← site_operate,axis_operate] at hs
  refine ⟨_,_,?_,(site_injective hs).symm⟩
  split
  · unfold Supported at *
    omega
  · exact hr

/-- A nonzero axial point determines both the index and the signed coordinate. -/
private theorem positive_distinct (i j : Fin 3) (r v : ℤ) (hr : r ≠ 0)
    (e : axis i r = axis j v) : i = j ∧ r = v := by
  have h := congrFun (congrArg site e) i
  rw [site_axis,site_axis,if_pos rfl] at h
  by_cases t : i = j
  · exact ⟨t,(by simpa only [if_pos t] using h)⟩
  · exact (hr (by simpa only [if_neg t] using h)).elim

/-- At radius one test for squared distance two. At radius two test for a common
neighbor inside the crystal. Under `Core` these cases correspond to odd and even scale. -/
def Near (m : ℕ) (d : ℤ) (p q : FCC.Point) : Prop :=
  (d = 1 ∧ quadrance p q = 2) ∨
  (d = 2 ∧ ∃ z, Inside m z ∧ quadrance p z = 2 ∧ quadrance z q = 2)

/-- A preserving map carries a direct edge or a two-edge witness to one of the same kind. -/
theorem Near.map {p q : FCC.Point} (h : Near m d p q)
    (hf : Preserves m f) (hp : Inside m p) (hq : Inside m q) : Near m d (f p) (f q) := by
  rcases h with ⟨e,t⟩|⟨e,z,hz,a,b⟩
  · exact Or.inl ⟨e,hf.edges hp hq t⟩
  · exact Or.inr ⟨e,f z,hf.maps _ hz,hf.edges hp hz a,hf.edges hz hq b⟩

/-- A signed site on one axis is near the positive site on every different axis. -/
private theorem axes_near (hd : Core m d) (hr : Supported d r) (ij : i ≠ j) :
    Near m d (axis i r) (axis j d) := by
  rcases hd with ⟨hm,⟨rfl,-⟩|⟨rfl,he⟩⟩
  · left
    refine ⟨rfl,?_⟩
    rcases hr with rfl|rfl <;> fin_cases i <;> fin_cases j <;> first | decide | exact (ij rfl).elim
  · right
    -- At even scale the coordinate midpoint is a lattice neighbor of both sites.
    let z : FCC.Point := shift (axis i (r / 2)) (axis j 1)
    have e : peak z = 1 ∧ mass z = 2 ∧ quadrance (axis i r) z = 2 ∧ quadrance z (axis j 2) = 2 := by
      dsimp [z]
      rcases hr with rfl|rfl <;> fin_cases i <;> fin_cases j <;> first | decide | exact (ij rfl).elim
    refine ⟨rfl,z,?_,e.2.2⟩
    rw [Inside,e.1,e.2.1]
    omega

/-- The positive and negative sites on one axis cannot satisfy this nearness test. -/
private theorem not_near_opposite (hr : Supported d r) (i : Fin 3) :
    ¬ Near m d (axis i r) (axis i (-r)) := by
  rintro (⟨rfl,e⟩|⟨rfl,z,_,a,b⟩)
  · have bad (i : Fin 3) (v : ℤ) (h : Supported 1 v) :
        quadrance (axis i v) (axis i (-v)) ≠ 2 := by
      rcases h with rfl|rfl <;> fin_cases i <;> decide
    exact bad i r hr e
  · have s := small_step a i
    have t := small_step b i
    rw [site_axis,if_pos rfl,abs_le] at s
    rw [site_axis,if_pos rfl,abs_le] at t
    unfold Supported at hr
    omega

/-- A signed site and a positive site on different axes must map to different axes. -/
private theorem image_different_axis {k : Fin 3} (hd : Core m d)
    (hf : Preserves m f) (hr : Supported d r) (ij : i ≠ j)
    (hu : Supported d u) (hv : Supported d v)
    (e : f (axis i r) = axis k u) (t : f (axis j d) = axis k v) : False := by
  have hi := core_inside hd i hr
  have hj := core_inside hd j (.inl rfl)
  -- Coincident images contradict injectivity. Opposite images would contradict nearness.
  by_cases eq : u = v
  · have ur : r ≠ 0 := by unfold Supported at hr; unfold Core at hd; omega
    rw [eq,← t] at e
    exact ij (positive_distinct _ _ _ _ ur (hf.inj hi hj e)).1
  · have a := (axes_near hd hr ij).map hf hi hj
    have neg : v = -u := by unfold Supported at hu hv; omega
    rw [e,t,neg] at a
    exact not_near_opposite hu k a

/-- On the six axial sites a preserving map agrees with a single signed permutation. -/
theorem axes_rigid (hd : Core m d) (hf : Preserves m f) :
    ∃ s, Fixed (operate s⁻¹ ∘ f) d := by
  choose π val hv e using fun i => axis_rep hd hf i (.inl rfl)
  have hinj : Function.Injective π := by
    intro i j eq
    by_contra ij
    have t := e i
    rw [eq] at t
    exact image_different_axis hd hf (.inl rfl) ij (hv i) (hv j) t (e j)
  -- The images of the positive sites give all three axis indices and their signs.
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective π ⟨hinj,Finite.surjective_of_injective hinj⟩
  let s : Signed := ⟨σ.symm, fun k => decide (val (σ.symm k) = -d)⟩
  have pos (i : Fin 3) : operate s (axis i d) = f (axis i d) := by
    rw [e,axis_operate]
    change axis (σ i) (if decide (val (σ.symm (σ i)) = -d) then -d else d) =
      axis (σ i) (val i)
    simp only [σ.symm_apply_apply,decide_eq_true_eq]
    rcases hv i with h|h <;> split <;> congr 1 <;> omega
  -- Undo that signed permutation to fix every positive reference site.
  let F := operate s⁻¹ ∘ f
  have hF : Preserves m F := (preserves_operate s⁻¹).comp hf
  have plus (i : Fin 3) : F (axis i d) = axis i d := by
    change operate s⁻¹ (f (axis i d)) = _
    rw [← pos]
    exact operate_inv s _
  refine ⟨s,?_⟩
  intro i r hr
  rcases hr with rfl|rfl
  · exact plus i
  -- An image on a different axis would conflict with the fixed positive site there.
  obtain ⟨k,v,hv,eq⟩ := axis_rep hd hF i (.inr rfl)
  by_cases ik : i = k
  · subst k
    rcases hv with rfl|rfl
    · have z := hF.inj (core_inside hd i (.inr rfl)) (core_inside hd i (.inl rfl))
        (eq.trans (plus i).symm)
      have r := congrFun (congrArg site z) i
      rw [site_axis,site_axis,if_pos rfl,if_pos rfl] at r
      unfold Core at hd
      exfalso
      omega
    · exact eq
  · exact (image_different_axis hd hF (.inr rfl) ik hv (.inl rfl) eq (plus k)).elim

/-- Conjugation by a signed permutation preserves pointwise fixation of the axial sites. -/
theorem Fixed.conj (h : Fixed f d) (s : Signed) :
    Fixed (operate s⁻¹ ∘ f ∘ operate s) d := by
  intro i r hr
  simp only [Function.comp_apply]
  rw [show f (operate s (axis i r)) = operate s (axis i r) from ?_,operate_inv]
  rw [axis_operate]
  apply h
  unfold Supported at hr ⊢
  split <;> omega

end Synergetics.Coxeter.Frame
