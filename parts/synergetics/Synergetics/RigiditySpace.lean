import Synergetics.Rigidity

/-!
# Spatial bar frameworks

Three translations and three angular rates account for the trivial motions.
A nondegenerate tetrahedron has six independent bar constraints. Each
individual bar is necessary for infinitesimal rigidity of this framework.

The six bars joining all pairs of four noncoplanar points have independent rates.
See [WhiteWhiteley1983], p. 483 and Corollary 4.2. Here `tetra_onto`
holds the first vertex still and solves for the other three
velocities. Deleting any bar leaves one internal motion.

The cube in [Fuller1975], Section 415.22, has a tetrahedron made
of face diagonals. Compare the 12 edges and six braces with
[ChoiEtAl2020], p. 3, (2.1)-(2.2). The count in [ConnellyEtAl2009],
p. 763, explains why fewer than six additions cannot suffice.
To prove sufficiency for this choice, `braced_onto` assigns the
tetrahedron rates first, then solves for each remaining corner.
These are first-order statements about bar constraints.

References
[WhiteWhiteley1983] Neil L. White and Walter Whiteley.
The Algebraic Geometry of Stresses in Frameworks.
SIAM Journal on Algebraic and Discrete Methods 4 (4), 1983. doi:10.1137/0604049

[ConnellyEtAl2009] R. Connelly, P. W. Fowler, S. D. Guest, B. Schulze and W. J. Whiteley.
When is a symmetric pin-jointed framework isostatic?.
International Journal of Solids and Structures 46, 762-773, 2009.
doi:10.1016/j.ijsolstr.2008.09.023

[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X

[ChoiEtAl2020] Gary P. T. Choi, Siheng Chen and L. Mahadevan.
Control of connectivity and rigidity in prismatic assemblies.
Proceedings of the Royal Society A 476, 20200485, 2020. doi:10.1098/rspa.2020.0485
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity

open Module
variable {n e : ℕ}

/-- The cross product gives the rotational part of a spatial velocity. -/
def cross3 (u x : Point) : Point :=
  ![u 1 * x 2 - u 2 * x 1, u 2 * x 0 - u 0 * x 2, u 0 * x 1 - u 1 * x 0]

/-- The first cross product coordinate uses the last two components. -/
private theorem crossX (u x : Point) : cross3 u x 0 = u 1 * x 2 - u 2 * x 1 := rfl
/-- The second cross product coordinate uses the third and first components. -/
private theorem crossY (u x : Point) : cross3 u x 1 = u 2 * x 0 - u 0 * x 2 := rfl
/-- The last cross product coordinate uses the first two components. -/
private theorem crossZ (u x : Point) : cross3 u x 2 = u 0 * x 1 - u 1 * x 0 := rfl

/-- Write the ordinary dot product as a sum of three coordinate products. -/
def dot3 (x y : Point) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- The first three parameters give the common translational velocity. -/
def translation (a : Fin 6 → ℝ) : Point := ![a 0,a 1,a 2]
/-- The remaining three parameters give the angular velocity. -/
def angular (a : Fin 6 → ℝ) : Point := ![a 3,a 4,a 5]

/-- A translation plus the cross product of angular rate and position. -/
def spaceMotion (p : Pose n 3) : (Fin 6 → ℝ) →ₗ[ℝ] Pose n 3 where
  toFun a i := translation a + cross3 (angular a) (p i)
  map_add' a b := by
    funext i j
    fin_cases j <;> simp [cross3,translation,angular,Matrix.cons_val_two] <;> ring
  map_smul' t a := by
    funext i j
    fin_cases j <;> simp [cross3,translation,angular,Matrix.cons_val_two] <;> ring

/-- Evaluate the rigid velocity at one joint of the placement. -/
theorem space_apply (p : Pose n 3) (a : Fin 6 → ℝ) (i : Fin n) :
    spaceMotion p a i = translation a + cross3 (angular a) (p i) := rfl

/-- Each bar rate pairs the endpoint displacement with the velocity difference. -/
theorem rate_dot3 (p u : Pose n 3) (b : Bars n e) (i : Fin e) :
    rates p b u i = dot3 (p (b i).1 - p (b i).2) (u (b i).1 - u (b i).2) := by
  rw [rates_apply,Fin.sum_univ_three]
  rfl

/-- Subtracting two rigid velocities cancels their common translation. -/
private theorem space_diff (p : Pose n 3) (a : Fin 6 → ℝ) (i j : Fin n) :
    spaceMotion p a i - spaceMotion p a j = cross3 (angular a) (p i - p j) := by
  funext r
  fin_cases r <;> simp [space_apply,cross3,Matrix.cons_val_two] <;> ring

/-- Translations and infinitesimal rotations make every bar rate zero. -/
theorem space_motion_preserves (p : Pose n 3) (b : Bars n e) :
    LinearMap.range (spaceMotion p) ≤ Motions p b := by
  rintro _ ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  rw [rate_dot3,space_diff]
  simp only [dot3,crossX,crossY,crossZ,Pi.zero_apply]
  ring

/-- A vanishing cross product forces the corresponding scalar triple product to vanish. -/
private theorem triple_zero {u x : Point} (h : cross3 u x = 0) (y : Point) :
    triple u x y = 0 := by
  have e : triple u x y = dot3 (cross3 u x) y := by
    simp only [triple,dot3,crossX,crossY,crossZ]
    ring
  rw [e,h]
  simp [dot3]

/-- Resolve one coordinate in a three-vector basis after multiplying through by its determinant. -/
private theorem reconstruct (u x y z : Point) (i : Fin 3) :
    triple x y z * u i =
      triple u y z * x i + triple u z x * y i + triple u x y * z i := by
  fin_cases i
  · change triple x y z * u 0 = triple u y z * x 0 + triple u z x * y 0 + triple u x y * z 0
    unfold triple
    ring
  · change triple x y z * u 1 = triple u y z * x 1 + triple u z x * y 1 + triple u x y * z 1
    unfold triple
    ring
  · change triple x y z * u 2 = triple u y z * x 2 + triple u z x * y 2 + triple u x y * z 2
    unfold triple
    ring

/-- Four affinely independent sites already determine the ambient motion. -/
theorem space_motion_injective {p : Pose n 3} {i j k l : Fin n}
    (h : orient (p i) (p j) (p k) (p l) ≠ 0) :
    Function.Injective (spaceMotion p) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  -- Compare every velocity with the one at the chosen base vertex.
  have hz (r : Fin n) : cross3 (angular a) (p r - p i) = 0 := by
    rw [← space_diff,ha]
    simp
  -- Three independent displacements force the angular velocity to vanish.
  have rot : angular a = 0 := by
    funext t
    apply mul_left_cancel₀ h
    unfold orient
    rw [reconstruct, triple_zero (hz k), triple_zero (hz l), triple_zero (hz j)]
    simp
  -- The velocity at the base vertex now gives the translation alone.
  have tr := congrFun ha i
  rw [space_apply,rot] at tr
  have hzero : cross3 0 (p i) = 0 := by
    funext t
    fin_cases t <;> simp [cross3,Matrix.cons_val_two]
  rw [hzero,add_zero] at tr
  funext t
  fin_cases t
  · exact congrFun tr 0
  · exact congrFun tr 1
  · exact congrFun tr 2
  · exact congrFun rot 0
  · exact congrFun rot 1
  · exact congrFun rot 2

/-- Fewer than three constraints per joint minus six forces a nontrivial infinitesimal motion. -/
theorem spatial_deficit (p : Pose n 3) (b : Bars n e) (h : e+6 < 3*n) :
    Flexible p b (spaceMotion p) :=
  flexible_of_count _ _ _ (by omega)

/-- The strict incidence inequality expresses at least one nontriangular
face on a closed sphere whose faces all have at least three sides. -/
theorem nontriangular_flexible (p : Pose n 3) (b : Bars n e) {f : ℕ}
    (euler : n+f=e+2) (incidence : 3*f < 2*e) : Flexible p b (spaceMotion p) :=
  spatial_deficit p b (by omega)

/-- Edge order 01, 02, 03, 12, 13, 23. -/
def tetraBars : Bars 4 6 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- The four points have nonzero oriented volume. -/
def Solid (p : Pose 4 3) : Prop := orient (p 0) (p 1) (p 2) (p 3) ≠ 0

/-- Use the cross products of three directions to solve for a velocity with prescribed projections. -/
private def solve3 (x y z : Point) (a b c : ℝ) : Point := fun i =>
  (a * cross3 y z i + b * cross3 z x i + c * cross3 x y i) / triple x y z

/-- When the directions are independent the three dot products recover the requested data. -/
private theorem solve3_spec {x y z : Point} (h : triple x y z ≠ 0) (a b c : ℝ) :
    dot3 x (solve3 x y z a b c) = a ∧
    dot3 y (solve3 x y z a b c) = b ∧
    dot3 z (solve3 x y z a b c) = c := by
  simp only [dot3,solve3,crossX,crossY,crossZ]
  refine ⟨?_,?_,?_⟩
  all_goals
    field_simp
    unfold triple
    ring

/-- With the first velocity zero, reversing both differences leaves the bar rate unchanged. -/
private theorem tail_rate (o x u : Point) : dot3 (o - x) (0 - u) = dot3 (x-o) u := by
  simp only [dot3,Pi.sub_apply,Pi.zero_apply]
  ring

/-- Expand a rate in displacement vectors based at a common point. -/
private theorem mixed_rate (o x y u v : Point) :
    dot3 (x - y) (u - v) =
      dot3 (x-o) u + dot3 (y-o) v - dot3 (x-o) v - dot3 (y-o) u := by
  simp only [dot3,Pi.sub_apply]
  ring

/-- Prescribe all six bar readings independently via a reciprocal basis
of the three edges emanating from vertex zero. -/
theorem tetra_onto {p : Pose 4 3} (h : Solid p) :
    Function.Surjective (rates p tetraBars) := by
  intro s
  -- Solve in the three directions from the first vertex.
  let u := solve3 (p 1 - p 0) (p 2 - p 0) (p 3 - p 0)
  let a := u (s 0) 0 0
  let b := u (s 0+s 1-s 3) (s 1) 0
  let c := u (s 0+s 2-s 4) (s 1+s 2-s 5) (s 2)
  have hd : triple (p 1 - p 0) (p 2 - p 0) (p 3 - p 0) ≠ 0 := h
  -- Record all nine projections of the other three velocities.
  obtain ⟨ax,ay,az⟩ := solve3_spec hd (s 0) 0 0
  obtain ⟨bx,by',bz⟩ := solve3_spec hd (s 0+s 1-s 3) (s 1) 0
  obtain ⟨cx,cy,cz⟩ := solve3_spec hd (s 0+s 2-s 4) (s 1+s 2-s 5) (s 2)
  refine ⟨![0,a,b,c],?_⟩
  funext i
  rw [rate_dot3]
  -- The first three bars each read one projection directly.
  fin_cases i
  · change dot3 (p 0-p 1) (0-a) = s 0
    rw [tail_rate]
    exact ax
  · change dot3 (p 0-p 2) (0-b) = s 1
    rw [tail_rate]
    exact by'
  · change dot3 (p 0-p 3) (0-c) = s 2
    rw [tail_rate]
    exact cz
  -- Expand the remaining bars about the fixed vertex to recover the mixed terms.
  · change dot3 (p 1-p 2) (a-b) = s 3
    rw [mixed_rate (p 0)]
    dsimp only [a,b,u]
    rw [ax,by',bx,ay]
    ring
  · change dot3 (p 1-p 3) (a-c) = s 4
    rw [mixed_rate (p 0)]
    dsimp only [a,c,u]
    rw [ax,cz,cx,az]
    ring
  · change dot3 (p 2-p 3) (b-c) = s 5
    rw [mixed_rate (p 0)]
    dsimp only [b,c,u]
    rw [by',cz,cy,bz]
    ring

/-- Every infinitesimal motion of a solid tetrahedron comes from a rigid velocity. -/
theorem tetra_rigid {p : Pose 4 3} (h : Solid p) :
    Motions p tetraBars = LinearMap.range (spaceMotion p) :=
  rigid_of_onto (space_motion_preserves _ _)
    (space_motion_injective (i := 0) (j := 1) (k := 2) (l := 3) h) (tetra_onto h) rfl

/-- Twelve coordinates split into six independent bar readings and
six rigid-body velocity parameters. Reversing signs adds no dimensions. -/
theorem tetra_dimensions {p : Pose 4 3} (h : Solid p) :
    finrank ℝ (Pose 4 3) = 12 ∧
    finrank ℝ (Strains p tetraBars) = 6 ∧
    finrank ℝ (Motions p tetraBars) = 6 ∧
    finrank ℝ (Stress p tetraBars) = 0 ∧
    internal p tetraBars (spaceMotion p) = 0 := by
  have hr := rank_of_onto (tetra_onto h)
  have hk := rank_nullity p tetraBars
  have hs := stress_dim p tetraBars
  refine ⟨velocity_dim 4 3,hr,by omega,by omega,?_⟩
  unfold internal
  rw [tetra_rigid h,Nat.sub_self]

/-- The four reference corners are not coplanar. -/
theorem reference_solid : Solid reference := by
  change orient v w z apex ≠ 0
  rw [reference_det]
  norm_num

/-- The reference tetrahedron admits only rigid velocities. -/
theorem reference_rigid :
    Motions reference tetraBars = LinearMap.range (spaceMotion reference) :=
  tetra_rigid reference_solid

/-- The reference placement has six independent rates and six motion parameters. -/
theorem reference_rank : finrank ℝ (Strains reference tetraBars) = 6 ∧
    finrank ℝ (Motions reference tetraBars) = 6 :=
  ⟨(tetra_dimensions reference_solid).2.1,(tetra_dimensions reference_solid).2.2.1⟩

/-- Delete a chosen bar and keep the remaining indices in order. -/
def omitBar (b : Bars n (e+1)) (k : Fin (e+1)) : Bars n e :=
  fun j => b (k.succAbove j)

/-- Extend a prescribed list of rates by zero at the deleted index and solve the full system. -/
theorem omit_onto {p : Pose n 3} {b : Bars n (e+1)}
    (h : Function.Surjective (rates p b)) (k : Fin (e+1)) :
    Function.Surjective (rates p (omitBar b k)) := by
  intro s
  obtain ⟨u,hu⟩ := h (k.insertNth (α := fun _ => ℝ) 0 s)
  refine ⟨u,?_⟩
  funext j
  change rates p b u (k.succAbove j) = s j
  rw [hu,Fin.insertNth_apply_succAbove]

/-- Removing any of the six bars leaves exactly one internal first-order motion. -/
theorem five_bars {p : Pose 4 3} (h : Solid p) (k : Fin 6) :
    finrank ℝ (Strains p (omitBar tetraBars k)) = 5 ∧
    finrank ℝ (Motions p (omitBar tetraBars k)) = 7 ∧
    internal p (omitBar tetraBars k) (spaceMotion p) = 1 ∧
    Flexible p (omitBar tetraBars k) (spaceMotion p) := by
  -- The surviving rows remain independent, so deleting one adds exactly one motion.
  have hr := rank_of_onto (omit_onto (tetra_onto h) k)
  have hk := rank_nullity p (omitBar tetraBars k)
  have hs := (tetra_dimensions h).2.2.1
  rw [tetra_rigid h] at hs
  refine ⟨hr,by omega,?_,spatial_deficit _ _ (by decide)⟩
  unfold internal
  omega

/-- The odd-parity tetrahedron followed by its four opposite cube corners. -/
def cubeSites : Pose 8 3 := Fin.append reference ![![0,1,1],![1,0,1],![1,1,0],![0,0,0]]

/-- Each successive group gives the three axis-aligned edges incident
with one even-parity corner, in x, y, z order. -/
def cubeEdges : Bars 8 12 :=
  ![(4,3),(4,2),(4,1), (5,2),(5,3),(5,0), (6,1),(6,0),(6,3), (7,0),(7,1),(7,2)]

/-- Join the first four cube corners in the six pairs of the reference tetrahedron. -/
def cubeBraces : Bars 8 6 := fun i =>
  ((tetraBars i).1.castAdd 4,(tetraBars i).2.castAdd 4)

/-- Combine the six face diagonals with the twelve edges of the cube. -/
def bracedCube : Bars 8 18 := Fin.append cubeBraces cubeEdges

/-- With the four reference velocities fixed, solve the incident bar
equations independently, one coordinate at a time. -/
private def cubeLift (u : Pose 4 3) (s : Fin 12 → ℝ) : Pose 8 3 := Fin.append u
  ![![u 3 0 - s 0, u 2 1 + s 1, u 1 2 + s 2],
    ![u 2 0 + s 3, u 3 1 - s 4, u 0 2 + s 5],
    ![u 1 0 + s 6, u 0 1 + s 7, u 3 2 - s 8],
    ![u 0 0 - s 9, u 1 1 - s 10, u 2 2 - s 11]]

/-- The four added velocities realize all twelve prescribed axis edge rates. -/
private theorem cube_lift_edges (u : Pose 4 3) (s : Fin 12 → ℝ) :
    rates cubeSites cubeEdges (cubeLift u s) = s := by
  funext i
  rw [rate_dot3]
  -- At each outer corner the incident edges read one velocity component apiece.
  fin_cases i
  · change (0-1)*(u 3 0 - s 0 - u 3 0) +
        (1-1)*(u 2 1 + s 1 - u 3 1) +
        (1-1)*(u 1 2 + s 2 - u 3 2) = s 0
    ring
  · change (0-0)*(u 3 0 - s 0 - u 2 0) +
        (1-0)*(u 2 1 + s 1 - u 2 1) +
        (1-1)*(u 1 2 + s 2 - u 2 2) = s 1
    ring
  · change (0-0)*(u 3 0 - s 0 - u 1 0) +
        (1-1)*(u 2 1 + s 1 - u 1 1) +
        (1-0)*(u 1 2 + s 2 - u 1 2) = s 2
    ring
  -- At the next corner the edge in the second direction points toward a larger coordinate.
  · change (1-0)*(u 2 0 + s 3 - u 2 0) +
        (0-0)*(u 3 1 - s 4 - u 2 1) +
        (1-1)*(u 0 2 + s 5 - u 2 2) = s 3
    ring
  · change (1-1)*(u 2 0 + s 3 - u 3 0) +
        (0-1)*(u 3 1 - s 4 - u 3 1) +
        (1-1)*(u 0 2 + s 5 - u 3 2) = s 4
    ring
  · change (1-1)*(u 2 0 + s 3 - u 0 0) +
        (0-0)*(u 3 1 - s 4 - u 0 1) +
        (1-0)*(u 0 2 + s 5 - u 0 2) = s 5
    ring
  -- The third outer corner has its zero coordinate in the third position.
  · change (1-0)*(u 1 0 + s 6 - u 1 0) +
        (1-1)*(u 0 1 + s 7 - u 1 1) +
        (0-0)*(u 3 2 - s 8 - u 1 2) = s 6
    ring
  · change (1-1)*(u 1 0 + s 6 - u 0 0) +
        (1-0)*(u 0 1 + s 7 - u 0 1) +
        (0-0)*(u 3 2 - s 8 - u 0 2) = s 7
    ring
  · change (1-1)*(u 1 0 + s 6 - u 3 0) +
        (1-1)*(u 0 1 + s 7 - u 3 1) +
        (0-1)*(u 3 2 - s 8 - u 3 2) = s 8
    ring
  -- At the origin all three signed differences have the same orientation.
  · change (0-1)*(u 0 0 - s 9 - u 0 0) +
        (0-0)*(u 1 1 - s 10 - u 0 1) +
        (0-0)*(u 2 2 - s 11 - u 0 2) = s 9
    ring
  · change (0-0)*(u 0 0 - s 9 - u 1 0) +
        (0-1)*(u 1 1 - s 10 - u 1 1) +
        (0-0)*(u 2 2 - s 11 - u 1 2) = s 10
    ring
  · change (0-0)*(u 0 0 - s 9 - u 2 0) +
        (0-0)*(u 1 1 - s 10 - u 2 1) +
        (0-1)*(u 2 2 - s 11 - u 2 2) = s 11
    ring

/-- Adding the outer corners leaves the tetrahedron rates unchanged. -/
private theorem cube_lift_braces (u : Pose 4 3) (s : Fin 12 → ℝ) :
    rates cubeSites cubeBraces (cubeLift u s) = rates reference tetraBars u := by
  funext i
  simp only [rates_apply,cubeSites,cubeBraces,cubeLift,Fin.append_left]

/-- Arbitrary rates on the twelve cube edges can be realized. -/
theorem cube_onto : Function.Surjective (rates cubeSites cubeEdges) :=
  fun s => ⟨cubeLift 0 s,cube_lift_edges 0 s⟩

/-- Every assignment of the six brace rates and twelve edge rates has a velocity solution. -/
theorem braced_onto : Function.Surjective (rates cubeSites bracedCube) := by
  intro t
  -- Split the requested rates into the six diagonals and twelve edges.
  let s : Fin 12 → ℝ := fun i => t (Fin.natAdd 6 i)
  obtain ⟨u,hu⟩ := tetra_onto reference_solid (fun i => t (Fin.castAdd 12 i))
  refine ⟨cubeLift u s,?_⟩
  funext i
  -- Check the two groups separately because the lift keeps all four inner velocities fixed.
  refine Fin.addCases (m := 6) (n := 12) ?_ ?_ i
  · intro j
    have he := congrFun ((cube_lift_braces u s).trans hu) j
    simp only [rates_apply,bracedCube,Fin.append_left] at he ⊢
    exact he
  · intro j
    have he := congrFun (cube_lift_edges u s) j
    simp only [rates_apply,bracedCube,Fin.append_right] at he ⊢
    exact he

/-- Four noncoplanar corners already distinguish the six rigid motion parameters. -/
theorem cube_motion_injective : Function.Injective (spaceMotion cubeSites) :=
  space_motion_injective (i := 0) (j := 1) (k := 2) (l := 3) reference_solid

/-- The twelve cube edges alone allow a nontrivial infinitesimal motion. -/
theorem cube_flexible : Flexible cubeSites cubeEdges (spaceMotion cubeSites) :=
  spatial_deficit _ _ (by decide)

/-- Even with arbitrary endpoints, five extra bars cannot suffice. -/
theorem cube_brace_minimum (b : Bars 8 e) (he : e < 6) :
    Flexible cubeSites (Fin.append cubeEdges b) (spaceMotion cubeSites) :=
  spatial_deficit _ _ (by omega)

/-- The six chosen face diagonals leave only rigid velocities. -/
theorem braced_cube_rigid :
    Motions cubeSites bracedCube = LinearMap.range (spaceMotion cubeSites) :=
  rigid_of_onto (space_motion_preserves _ _) cube_motion_injective braced_onto rfl

/-- The brace set raises rank from twelve to eighteen and removes all six internal motions. -/
theorem cube_dimensions :
    finrank ℝ (Strains cubeSites cubeEdges) = 12 ∧
    internal cubeSites cubeEdges (spaceMotion cubeSites) = 6 ∧
    finrank ℝ (Strains cubeSites bracedCube) = 18 ∧
    internal cubeSites bracedCube (spaceMotion cubeSites) = 0 := by
  have h := rank_of_onto cube_onto
  have hk := rank_nullity cubeSites cubeEdges
  refine ⟨h,?_,rank_of_onto braced_onto,?_⟩
  · unfold internal
    rw [LinearMap.finrank_range_of_inj cube_motion_injective,finrank_pi,Fintype.card_fin]
    omega
  · unfold internal
    rw [braced_cube_rigid,Nat.sub_self]

end Synergetics.Rigidity
end
