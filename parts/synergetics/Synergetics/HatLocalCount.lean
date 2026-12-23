import Synergetics.HatLocal

/-!
# An eight-to-one bound for opposite-handed Hat neighbors

For any finite family A of aligned tiles of one hand in a tiling, let B
consist of opposite-handed tiles meeting at least one of their five probes.
Then |A| ≤ 8 |B|. The two families may occupy different regions. The result
is a local finite counting inequality, without any limiting frequency claim.

Figure 2.1 of [SmithEtAl2024] shows a cluster with one reflected Hat
and eight of the other hand. The eight positions in `pins` serve a counting
argument. Each tile in the initial family needs a tile of the
other hand at a probe. That tile can account for at most eight
members of the family, by unique ownership of the test kites.

The bound `Tiling.handedness_bound` holds for either hand and
any finite family in the aligned tiling. It implies infinitely
many tiles of each hand. For a frequency calculation using two
substitution matrices see [Labbe2025], p. 2, footnote 1. The finite
inequality alone gives no exact frequency.

References
[SmithEtAl2024] D. Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss.
An aperiodic monotile.
Combinatorial Theory 4 (1), article 6, 2024. doi:10.5070/C64163843

[Labbe2025] Sebastien Labbe.
Metallic mean Wang tiles I: self-similarity, aperiodicity and minimality.
Forum of Mathematics, Sigma 13, e133, 2025. doi:10.1017/fms.2025.10069
-/

set_option autoImplicit false
namespace Synergetics.Hat.Aligned

/-- Reflect the placement by changing its center and reversing the rotation. -/
def reflect (a : Kite) : Kite := k (a.center.1+a.center.2) (-a.center.2) (-a.dir)

/-- A product of placements rotates the second center before translating it and adds the directions. -/
private theorem mul_view (a b : Kite) : a*b =
    ⟨a.center + rot a.dir b.center,a.dir+b.dir⟩ := rfl

/-- Mirroring a placed kite reflects the placement and mirrors the reference kite. -/
theorem mirror_mul (a b : Kite) : mirror (a*b) = reflect a * mirror b := by
  rcases a with ⟨u,d⟩
  fin_cases d <;> simp [mirror,reflect,mul_view,k,rot,Fin.neg_def] <;>
    repeat' constructor
  all_goals (open Fin.CommRing in ring)

/-- Switch hands by reflecting the placement and mirroring its input. -/
theorem place_other (h : Bool) (b x : Kite) :
    place (!h) b x = place h (reflect b) (mirror x) := by
  rw [place,place,← mirror_mul]
  cases h <;> simp [mirror_twice]

/-- Eight test cells in the coordinates of a fixed reflected Hat. -/
def pins : List Kite :=
  [k 0 2 1, k 2 (-1) 4, k 1 (-1) 3, k (-1) 1 5,
   k (-1) 1 2, k 2 0 2, k (-1) (-1) 5, k 1 1 0]

/- If a probe of a direct hat hits the reflected central hat, then
either the direct hat meets one of the eight pins or the two hats
overlap. The 5 × 8 cases are checked by kernel reduction. -/
set_option maxHeartbeats 1000000 in
/-- Check all forty probe and kite choices for a pin hit or an overlap. -/
private theorem cert :
    (probes.all fun p => hat.all fun x =>
      (pins ++ hat.map mirror).any fun q => (cells (mirror x * p⁻¹)).contains q) = true := by
  decide

/-- Read a witness from the finite check for any probe and reference kite. -/
private theorem hits {p x : Kite} (hp : p ∈ probes) (hx : x ∈ hat) :
    ∃ q ∈ pins ++ hat.map mirror, q ∈ cells (mirror x * p⁻¹) := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp cert p hp) x hx
  simpa using List.any_eq_true.mp c

/-- Every tile which uses b as a witness occupies at least one pin
of b. This bounds the possible multiplicity of a witness. -/
theorem Tiling.pin {T : Set Tile} (tiles : Tiling T) {h : Bool} {a b p : Kite}
    (ha : (h,a) ∈ T) (hb : (!h,b) ∈ T) (hp : p ∈ probes)
    (hit : place h a p ∈ footprint (!h,b)) :
    ∃ q ∈ pins, place h (reflect b) q ∈ footprint (h,a) := by
  obtain ⟨x,hx,e⟩ := List.mem_map.mp hit
  change place (!h) b x = place h a p at e
  rw [place_other] at e
  -- Express the shared probe in the frame of the opposite tile.
  have ee : reflect b * mirror x = a * p := by
    cases h
    · exact e
    · change mirror (reflect b * mirror x) = mirror (a*p) at e
      simpa only [mirror_twice] using congrArg mirror e
  have ae : a = reflect b * (mirror x * p⁻¹) := by
    rw [← mul_assoc,ee,mul_inv_cancel_right]
  obtain ⟨q,hq,hqc⟩ := hits hp hx
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp hqc
  have occupied : place h (reflect b) q ∈ footprint (h,a) := by
    apply List.mem_map.mpr
    refine ⟨y,hy,?_⟩
    change place h a y = _
    rw [ae,place_mul,eq]
  -- A hit inside the opposite footprint would give a kite two different owners.
  rcases List.mem_append.mp hq with hq|hq
  · exact ⟨q,hq,occupied⟩
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  have occupied' : place h (reflect b) (mirror z) ∈ footprint (!h,b) := by
    exact List.mem_map.mpr ⟨z,hz,place_other h b z⟩
  have eq : (h,a) = (!h,b) :=
    (tiles _).unique ⟨ha,occupied⟩ ⟨hb,occupied'⟩
  cases h <;> cases eq

variable {T : Set Tile}

/-- Choose the unique tile covering a kite in this tiling. -/
noncomputable def Tiling.owner (tiles : Tiling T) (p : Kite) : Tile :=
  Classical.choose (tiles p)

/-- Any tiling member covering a kite is its chosen owner. -/
theorem Tiling.owner_of (tiles : Tiling T) {t : Tile} (ht : t ∈ T) {p : Kite}
    (hp : p ∈ footprint t) : tiles.owner p = t :=
  (tiles p).unique (Classical.choose_spec (tiles p)).1 ⟨ht,hp⟩

/-- The opposite-handed tiles actually encountered at the probes of A. -/
noncomputable def Tiling.opposites (tiles : Tiling T) (h : Bool) (A : Finset Kite) :
    Finset Tile :=
  ((A ×ˢ probes.toFinset).image fun ap => tiles.owner (place h ap.1 ap.2)).filter
    fun s => s.1 ≠ h

/-- Characterize the opposite tiles as members of the other hand covering at least one probe of the
family. -/
theorem Tiling.mem_opposites (tiles : Tiling T) {h : Bool} {A : Finset Kite} {s : Tile} :
    s ∈ tiles.opposites h A ↔
      s ∈ T ∧ s.1 ≠ h ∧ ∃ a ∈ A, ∃ p ∈ probes, place h a p ∈ footprint s := by
  rw [Tiling.opposites, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a,p⟩,hap,rfl⟩,ne⟩
    obtain ⟨ha,hp⟩ := Finset.mem_product.mp hap
    obtain ⟨hs,owns⟩ := (Classical.choose_spec (tiles (place h a p))).1
    exact ⟨hs,ne,a,ha,p,List.mem_toFinset.mp hp,owns⟩
  · rintro ⟨hs,ne,a,ha,p,hp,hit⟩
    exact ⟨⟨(a,p),Finset.mem_product.mpr ⟨ha,List.mem_toFinset.mpr hp⟩,tiles.owner_of hs hit⟩,ne⟩

/-- Each finite family of aligned Hats of either hand witnesses at
least one eighth as many distinct Hats of the other hand locally. -/
theorem Tiling.handedness_bound (tiles : Tiling T) (h : Bool) (A : Finset Kite)
    (ha : ∀ a ∈ A, (h,a) ∈ T) : A.card ≤ 8 * (tiles.opposites h A).card := by
  let near := fun s : Tile =>
    pins.toFinset.image fun q => (tiles.owner (place h (reflect s.2) q)).2
  -- Cover the family by the sets of at most eight owners assigned to opposite tiles.
  have sub : A ⊆ (tiles.opposites h A).biUnion near := by
    intro a ain
    obtain ⟨p,hp,⟨j,b⟩,hb,ne,hit⟩ := tiles.opposite_near (ha a ain)
    change j ≠ h at ne
    have e : j = !h := by cases j <;> cases h <;> simp_all
    subst j
    obtain ⟨q,hq,hqa⟩ := tiles.pin (ha a ain) hb hp hit
    apply Finset.mem_biUnion.mpr
    refine ⟨(!h,b),tiles.mem_opposites.mpr ⟨hb,ne,a,ain,p,hp,hit⟩,?_⟩
    exact Finset.mem_image.mpr
      ⟨q,List.mem_toFinset.mpr hq,congrArg Prod.snd (tiles.owner_of (ha a ain) hqa)⟩
  -- Sum the cardinality bounds without needing these sets to be disjoint.
  apply (Finset.card_le_card sub).trans
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro s _
  exact Finset.card_image_le.trans (by decide : pins.toFinset.card ≤ 8)

/-- In particular neither handedness can be restricted to a finite patch. -/
theorem Tiling.infinite_hand (tiles : Tiling T) (h : Bool) :
    Set.Infinite {s ∈ T | s.1 = h} := by
  intro finite
  -- Finiteness on one side bounds every finite family on the other side.
  have other : Set.Finite {a | (!h,a) ∈ T} := by
    by_contra hi
    obtain ⟨A,sub,card⟩ := Set.Infinite.exists_subset_card_eq hi (8 * finite.toFinset.card + 1)
    have ss : tiles.opposites (!h) A ⊆ finite.toFinset := by
      intro t ht
      obtain ⟨ht,ne,_⟩ := tiles.mem_opposites.mp ht
      apply finite.mem_toFinset.mpr
      refine ⟨ht,?_⟩
      cases e : t.1 <;> cases h <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
    have b := tiles.handedness_bound (!h) A (fun _ ha => sub ha)
    have c := Finset.card_le_card ss
    omega
  have ft : T.Finite := by
    apply (finite.union (other.image (fun a => (!h,a)))).subset
    rintro ⟨j,a⟩ ht
    by_cases e : j = h
    · exact Or.inl ⟨ht,e⟩
    have e' : j = !h := by cases j <;> cases h <;> simp_all
    subst j
    exact Or.inr ⟨a,ht,rfl⟩
  -- Finitely many finite footprints cannot cover the infinite set of kites.
  have covered := ft.biUnion (t := fun t => {p | p ∈ footprint t})
    (fun t _ => (footprint t).finite_toSet)
  letI : Infinite Kite := Infinite.of_injective (fun x : ℤ => k x 0 0)
    (fun _ _ e => congrArg (fun p => p.center.1) e)
  apply (Set.infinite_univ (α := Kite))
  apply covered.subset
  intro p _
  obtain ⟨t,⟨ht,hp⟩,_⟩ := tiles p
  exact Set.mem_iUnion₂.mpr ⟨t,ht,hp⟩

/-! ## Geometric interpretation of every placement

In the coordinates of the checked boundary, each placement carries the
four directed edges of each kite by one common distance-preserving map.
A reflection reverses the boundary orientation. -/

/-- The physical map of the drawing lattice induced by a placement. -/
def draw (h : Bool) (a : Kite) (z : Axial) : Axial :=
  let w := origin a + rot a.dir z
  if h then w.swap else w

/-- Evaluate the triangular lattice quadratic form on a coordinate difference. -/
def quadrance (p q : Axial) := tri (p-q).1 (p-q).2

/-- The drawing transform preserves squared distances in the triangular lattice metric. -/
theorem draw_preserves (h : Bool) (a : Kite) (p q : Axial) :
    quadrance (draw h a p) (draw h a q) = quadrance p q := by
  -- The common translation cancels in differences and the rotation preserves the quadratic form.
  have eq : rot a.dir (p-q) = rot a.dir p - rot a.dir q :=
    eq_sub_iff_add_eq.mpr (by rw [← rot_add,sub_add_cancel])
  have inv := rot_length a.dir (p-q)
  rw [eq] at inv
  unfold quadrance
  cases h
  · simpa [draw] using inv
  · simp only [draw,if_true,Prod.fst_sub,Prod.snd_sub,Prod.fst_swap,Prod.snd_swap,
      Prod.fst_add,Prod.snd_add]
    refine Eq.trans ?_ inv
    simp only [Prod.fst_sub,Prod.snd_sub,tri]
    ring

/-- Composing placements carries the kite origin by the direct drawing transform. -/
private theorem origin_mul (a p : Kite) :
    origin (a*p) = draw false a (origin p) := by
  rcases a with ⟨u,d⟩
  fin_cases d <;> ext <;> simp [mul_view,draw,origin,rot] <;> ring

/-- Direct placement carries every directed edge to its transformed endpoints. -/
private theorem edges_mul (a p : Kite) :
    edges (a*p) = (edges p).map fun e => (draw false a e.1,draw false a e.2) := by
  have dir : (a*p).dir = a.dir+p.dir := rfl
  simp [edges,origin_mul,dir,rot_comp,draw,rot_add,add_assoc]

set_option maxHeartbeats 600000 in
/-- Reflection reverses the edge order and exchanges the endpoints while swapping coordinates. -/
private theorem edges_mirror (p : Kite) :
    edges (mirror p) = (edges p).reverse.map fun e => (e.2.swap,e.1.swap) := by
  rcases p with ⟨u,d⟩
  fin_cases d <;> norm_num [edges,mirror,k,origin,rot,Fin.neg_def,Fin.sub_def,
    Prod.ext_iff] <;> repeat' constructor
  all_goals ring

/-- The abstractly placed kites are the physical images of the original
kites, including the reversal needed to keep boundary orientation consistent. -/
theorem edges_place (h : Bool) (a p : Kite) :
    edges (place h a p) =
      if h then (edges p).reverse.map fun e => (draw h a e.2,draw h a e.1)
      else (edges p).map fun e => (draw h a e.1,draw h a e.2) := by
  cases h
  · exact edges_mul a p
  · simp [place,edges_mirror,edges_mul,draw,List.map_reverse,Function.comp_def]

end Synergetics.Hat.Aligned
