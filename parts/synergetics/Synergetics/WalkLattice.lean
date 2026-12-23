import Synergetics.Distance
import Synergetics.WalkCertificate

/-!
# Connection to the foundations and the 201-site example

The shell graph and the walk alphabet agree at unit length. The solid used
for the new problem is a truncated octahedron, with a different cutoff from
the ordinary distance balls in the foundations.

Each move changes two coordinates by one in absolute step size.
This is the three-dimensional step set of [Koutschan2013],
Section 1.2, (1). The boundary in `inside_coordinates` also limits
the sum of absolute coordinates and fixes the parity of the sum.

At size two, Table 5 of [KaatzBultheel2019] gives 201 atoms and
948 bonds for the face-centered cubic truncated octahedron. Here
`nodes201` counts distinct sites. The sum in `directed_contacts201`
counts each bond once from each end. The table gives a check on
these totals. Walks of several steps require the neighbor relation
at each individual site.

References
[Koutschan2013] Christoph Koutschan.
Lattice Green's Functions of the Higher-Dimensional Face-Centered Cubic Lattices.
Preprint, version 2, 2013. arxiv:1108.2164

[KaatzBultheel2019] Forrest H. Kaatz and Adhemar Bultheel.
Magic Mathematical Relationships for Nanoclusters.
Nanoscale Research Letters 14, article 150, 2019. doi:10.1186/s11671-019-2939-5
-/

namespace Synergetics.FCC
open Synergetics.Lattice

/-- Use the three coordinates of a walk point as a lattice vector. -/
def site (p : Point) : Site := ![p.1, p.2.1, p.2.2]

/-- Reading back all three entries recovers the walk point uniquely. -/
theorem site_injective : Function.Injective site := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  have hx : x = a := congrFun h 0
  have hy : y = b := congrFun h 1
  have hz : z = c := congrFun h 2
  exact hx ▸ hy ▸ hz ▸ rfl

/-- Membership imposes a coordinate bound, a bound on total absolute size and a parity condition. -/
theorem inside_coordinates (m : ℕ) (p : Point) :
    Inside m p ↔
      (∀ i, |site p i| ≤ 2*(m:ℤ)) ∧
      |site p 0| + |site p 1| + |site p 2| ≤ 3*(m:ℤ) ∧
      2 ∣ site p 0 + site p 1 + site p 2 - (m:ℤ) := by
  -- Replace a universal coordinate test by its three cases.
  have h (f : Fin 3 → Prop) : (∀ i, f i) ↔ f 0 ∧ f 1 ∧ f 2 :=
    ⟨fun hh => ⟨hh _,hh _,hh _⟩, fun ⟨a,b,c⟩ i => by fin_cases i <;> assumption⟩
  rw [h]
  change Inside m p ↔ (|p.1| ≤ 2*(m:ℤ) ∧ |p.2.1| ≤ 2*(m:ℤ) ∧ |p.2.2| ≤ 2*(m:ℤ)) ∧
    |p.1| + |p.2.1| + |p.2.2| ≤ 3*(m:ℤ) ∧ 2 ∣ p.1+p.2.1+p.2.2-(m:ℤ)
  simp only [Inside, peak, mass, Nat.max_le, Int.abs_eq_natAbs]
  omega

/-- The allowed displacements are exactly the first lattice shell. -/
theorem moves_iff_shell (d : Point) : d ∈ moves ↔ site d ∈ shell 1 := by
  constructor
  · intro hd
    -- Check the twelve listed displacements against the shell description.
    rw [first_shell]
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide
  · intro h
    obtain ⟨x,y,z⟩ := d
    -- A shell point has only three possible values per coordinate.
    have bound (a : ℤ) (ha : |a| ≤ (↑(1:ℕ) : ℤ)) : a = -1 ∨ a = 0 ∨ a = 1 := by
      simp only [abs_le] at ha
      omega
    have a := bound x h.2.1
    have b := bound y h.2.2.1
    have c := bound z h.2.2.2.1
    rw [first_shell] at h
    change x^2+y^2+z^2 = 2 at h
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      rcases c with rfl|rfl|rfl <;> first | decide | norm_num at h

/-- In the chosen edge units the permitted steps are precisely the unit edges. -/
theorem moves_iff_unit (p d : Point) : d ∈ moves ↔
    edgeSq (embed (site p)) (embed (site (shift p d))) = 1 := by
  rw [← neighbor_iff, moves_iff_shell]
  have e : site (shift p d) - site p = site d := by
    apply site_ext
    · exact add_sub_cancel_left _ _
    · exact add_sub_cancel_left _ _
    · exact add_sub_cancel_left _ _
  rw [e]

/-- Enumerate the integers from minus twice the size through twice the size. -/
def axisList (m : ℕ) : List ℤ :=
  (List.range (4*m+1)).map fun (i : ℕ) => (i:ℤ)-2*(m:ℤ)

/-- The coordinate list contains exactly the integers within the axis bound. -/
theorem axis_mem (m : ℕ) (x : ℤ) : x ∈ axisList m ↔ x.natAbs ≤ 2*m := by
  simp only [axisList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨(x+2*m).toNat,by omega,by omega⟩

/-- Filter the three coordinate lists to the sites of the truncated octahedron. -/
def nodes (m : ℕ) : List Point :=
  ((axisList m).flatMap fun x =>
    (axisList m).flatMap fun y =>
      (axisList m).map fun z => (x,y,z)).filter fun p => decide (Inside m p)

/-- The filtered list contains every allowed point and no excluded point. -/
theorem nodes_mem (m : ℕ) (p : Point) : p ∈ nodes m ↔ Inside m p := by
  obtain ⟨x,y,z⟩ := p
  simp only [nodes, List.mem_filter, List.mem_flatMap, List.mem_map, axis_mem,
    decide_eq_true_eq]
  -- The peak bound supplies membership in all three axis lists.
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [Inside, peak, Nat.max_le] at h
  exact ⟨x,h.1.1,y,h.1.2.1,z,h.1.2.2,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- At size two the list has 201 entries with no repetitions. -/
theorem nodes201 : (nodes 2).length = 201 ∧ (nodes 2).Nodup := by decide +kernel

/-- The set of sites at size two has cardinality 201. -/
theorem cardinal201 : {p | Inside 2 p}.ncard = 201 := by
  have he : {p | Inside 2 p} = ((nodes 2).toFinset : Set Point) := by
    ext x
    simpa only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset] using (nodes_mem 2 x).symm
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup nodes201.2, nodes201.1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- At size two the sum of one-step counts is twice the 948 undirected bonds. -/
theorem directed_contacts201 : ((nodes 2).map (walks 2 1)).sum = 2*948 := by decide +kernel

/-- The size-two list has twelve distinct representatives. -/
theorem representative_count201 : (reps 2).length = 12 ∧ (reps 2).Nodup := by decide +kernel

end Synergetics.FCC
