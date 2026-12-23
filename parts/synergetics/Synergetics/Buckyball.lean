import Synergetics.Goldberg

/-!
# A labeled rotation system for truncated icosahedral C60

A site records a directed icosahedral edge. A block of five sites lies around
one old vertex. Its two cycle neighbors and its mate across the old edge
are its three bonds. A concrete certificate enumerates oriented face sides
and verifies that every directed bond is used once. This is a graph and
incidence statement. No physical geometry or bond length is assumed.

Each original vertex contributes a five-cycle. Label its five
outgoing edges in cyclic order and join opposite labels across each
old edge. This is the cycle case of [EibenEtAl2017], p. 2, (1).
The sites here play the role of those labels. A `Dart` instead
points along a bond of the resulting graph.

The counts in [AvishaiLuck2008], section 4, p. 15, can be checked
against `counts`. The two inverse tables in `incidence` give more
information. Each directed bond occupies one face slot, so a bond
traversed backwards has its own slot. The checks concern these
specific tables. They give no length or embedding to the bonds.

References
[EibenEtAl2017] Eduard Eiben, Robert Jajcay and Primoz Sparl.
Symmetry properties of generalized graph truncations.
Preprint, version 1, 2017. arxiv:1704.07165

[AvishaiLuck2008] Y. Avishai and J. M. Luck.
Tight-binding electronic spectra on graphs with spherical topology I: the effect of a magnetic
charge.
Preprint, version 2, 2008. arxiv:0801.1460
-/
set_option autoImplicit false
namespace Synergetics.Buckyball
set_option maxRecDepth 8192

/-- A site label between zero and fifty-nine. -/
abbrev V := Fin 60
/-- A site and one of its three outgoing bond directions. -/
abbrev Dart := V × Fin 3
/-- A position in the list of directed face sides. -/
abbrev Slot := Fin 180

/-- Advance one place in the current five-cycle. -/
def forward (i : V) : V := ⟨(5*(i.val/5)+(i.val+1)%5)%60, Nat.mod_lt _ (by decide)⟩
/-- Move to the preceding site in the same five-cycle. -/
def back (i : V) : V := ⟨(5*(i.val/5)+(i.val+4)%5)%60, Nat.mod_lt _ (by decide)⟩
/-- Use the table pairing the two ends of each old edge. -/
def across (i : V) : V := ([
    5,25,20,15,10,0,14,30,50,26,4,19,35,31,6,
    3,24,40,36,11,2,29,45,41,16,1,9,54,46,21,
    7,13,39,55,51,12,18,44,56,32,17,23,49,57,37,
    22,28,53,58,42,8,34,59,47,27,33,38,43,48,52] : List V)[i.val]'i.isLt

/-- The endpoint of the chosen directed bond. -/
def tip (d : Dart) : V :=
  if d.2 = 0 then forward d.1 else if d.2 = 1 then across d.1 else back d.1

/-- Reverse a directed bond by swapping forward and back and keeping the crossing direction. -/
def opposite (d : Dart) : Dart := (tip d, 2-d.2)

/-- Two sites are adjacent when a forward, crossing or backward step joins them. -/
def adj (i j : V) : Prop := forward i = j ∨ across i = j ∨ back i = j

/-- Each site has three distinct neighbors other than itself. -/
theorem trivalent : ∀ i : V, forward i ≠ i ∧ across i ≠ i ∧ back i ≠ i ∧
    forward i ≠ across i ∧ across i ≠ back i ∧ back i ≠ forward i := by decide +kernel

set_option maxHeartbeats 1500000 in
/-- Every bond reverses twice to itself and has distinct endpoints. -/
theorem reverse_bonds : ∀ i : V, ∀ d : Fin 3,
    opposite (opposite (i,d)) = (i,d) ∧ tip (i,d) ≠ i := by decide +kernel

/-- Each adjacency admits the reverse step. -/
theorem adj_symm {i j : V} (h : adj i j) : adj j i := by
  have f : ∀ a : V, back (forward a) = a ∧ across (across a) = a ∧
      forward (back a) = a := by decide +kernel
  -- Reverse the three kinds of move using the identities just checked.
  rcases h with rfl|rfl|rfl
  · exact .inr (.inr (f i).1)
  · exact .inr (.inl (f i).2.1)
  · exact .inl (f i).2.2

/-- Reachability by starting at a site and appending adjacent steps. -/
inductive Path (i : V) : V → Prop where
  | start : Path i i
  | step {j k : V} : Path i j → adj j k → Path i k

/-- The numbering gives a spanning tree by descent. -/
theorem connected (i j : V) : Path i j := by
  have dec : ∀ a : V, a = 0 ∨ back a < a ∨ across a < a := by decide +kernel
  -- Prove paths out of zero and the return to zero together by descent in the labels.
  have walk (a : V) : Path 0 a ∧ (Path i a → Path i 0) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      have lift (b : V) (ab : adj a b) (lt : b < a) : Path 0 a ∧ (Path i a → Path i 0) :=
        ⟨.step (ih b lt).1 (adj_symm ab),fun h => (ih b lt).2 (.step h ab)⟩
      rcases dec a with rfl|e|e
      · exact ⟨.start,id⟩
      · exact lift _ (.inr (.inr rfl)) e
      · exact lift _ (.inr (.inl rfl)) e
  -- Follow the path from zero after first reaching zero from the chosen start.
  have h := (walk j).1
  induction h with
  | start => exact (walk i).2 .start
  | step _ h ih => exact .step ih h

/-- First 12 blocks of size 5, then 20 blocks of size 6. -/
def readSide (s : Slot) : Dart :=
  (([
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,
    15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
    30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,
    45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
    0,5,9,26,25,1,1,25,29,21,20,2,2,20,24,
    16,15,3,3,15,19,11,10,4,4,10,14,6,5,0,
    6,14,13,31,30,7,7,30,34,51,50,8,8,50,54,
    27,26,9,11,19,18,36,35,12,12,35,39,32,31,13,
    16,24,23,41,40,17,17,40,44,37,36,18,21,29,28,
    46,45,22,22,45,49,42,41,23,27,54,53,47,46,28,
    32,39,38,56,55,33,33,55,59,52,51,34,37,44,43,
    57,56,38,42,49,48,58,57,43,47,53,52,59,58,48] : List V)[s.val]'s.isLt,
   if s.val < 60 then 0 else if s.val%2 = 0 then 1 else 2)

/-- Look up a directed bond by direction block and site to recover its face slot. -/
def writeSide (d : Dart) : Slot :=
  ([
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,
    15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,
    30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,
    45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,
    60,66,72,78,84,88,90,96,102,62,82,108,114,92,86,
    76,120,126,110,80,70,132,138,122,74,64,106,144,134,68,
    94,118,150,156,98,112,130,162,152,116,124,142,168,164,128,
    136,148,174,170,140,100,160,176,146,104,154,166,172,178,158,
    89,65,71,77,83,61,87,95,101,107,85,81,113,119,91,
    79,75,125,131,109,73,69,137,143,121,67,63,105,149,133,
    97,93,117,155,161,115,111,129,167,151,127,123,141,173,163,
    139,135,147,179,169,103,99,159,175,145,157,153,165,171,177] : List Slot)[60*d.2.val+d.1.val]'(by change _ < 180; omega)

/-- Advance cyclically within a block of five or six slots. -/
def nextSide (s : Slot) : Slot :=
  let k := if s.val < 60 then 5 else 6
  ⟨(k*(s.val/k)+(s.val+1)%k)%180, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 2500000 in
/-- Reading a bond's assigned slot recovers that bond. -/
theorem all_bonds : ∀ v : V, ∀ d : Fin 3, readSide (writeSide (v,d)) = (v,d) := by
  decide +kernel

set_option maxHeartbeats 2500000 in
/-- Looking up the bond in any slot returns the same slot. -/
theorem unique_side : ∀ s : Slot, writeSide (readSide s) = s := by decide +kernel

/-- The two inverse tables pair every face slot with exactly one directed bond. -/
def incidence : Slot ≃ Dart :=
  ⟨readSide, writeSide, unique_side, fun ⟨v,d⟩ => all_bonds v d⟩

set_option maxHeartbeats 2500000 in
/-- The next side of each face begins at the endpoint of this bond.
Successive faces around a vertex follow one 3-cycle. -/
theorem closed_faces : ∀ s : Slot, (readSide (nextSide s)).1 = tip (readSide s) ∧
    (readSide (nextSide s)).2 = (opposite (readSide s)).2 + 1 := by decide +kernel

/-- The starting site of a face side. -/
def corner (s : Slot) : V := (readSide s).1

set_option maxHeartbeats 4000000 in
/-- All five or six vertices in each face are distinct. -/
theorem simple_faces : ∀ s : Slot,
    let a := nextSide s
    let b := nextSide a
    let c := nextSide b
    let d := nextSide c
    let e := nextSide d
    corner s ≠ corner a ∧ corner s ≠ corner b ∧
    corner s ≠ corner c ∧ corner s ≠ corner d ∧
    if s.val < 60 then e = s else corner s ≠ corner e ∧ nextSide e = s := by
  decide +kernel

/-- The site, dart and slot sizes agree with index three and the Euler count for ninety edges. -/
theorem counts :
    Fintype.card V = 20*Goldberg.index 1 1 ∧
    Fintype.card Dart = 2*90 ∧ Fintype.card Slot = 12*5+20*6 ∧
    Fintype.card V + (12+20) = 90+2 := by
  simp [Fintype.card_prod, Goldberg.index]

end Synergetics.Buckyball
