# Questions from Carse and Fuller

Can two histories always continue together? Can five regular tetrahedra
meet in nine pairs? The answers depend on which continuations or contacts
are allowed. These Lean proofs test specific models inspired by the
readings. Other interpretations can give different questions.

## Histories and decisions

- History and Continuing order histories by extension. Any two histories
  have a common continuation in a nonempty system exactly when the system
  is connected ignoring direction and every fork can rejoin. If each
  history also has a strict extension, one rule can keep making progress
  while accommodating every request in sequence. In this case there is
  no final state. If instead each history can reach some maximal history,
  the same connectedness and rejoining conditions give a unique maximum.
- Roster asks when two voting groups can certify conflicting choices.
  For consistency, every allowed cross-group pair of nonempty signing
  sets must share a reliable signer. The numerical threshold accounts
  for overlap, unreliable signers and absences. It makes no claim about
  the legitimacy of a vote.
- Voice asks whether a single decision rule can make every requested
  public distinction. Each group of observationally linked worlds must
  share an available action. A reply can change a log while leaving
  the public result fixed.
- Settlement gives two systems of reading identifiers that agree through
  any chosen finite date and diverge at the next date.

## Counting and placing pieces

HalfSource gives a counting argument with at most one corner identification
per pair and no triple contacts. Five pieces suffice for the abstract
nine-pair pattern. The theorem sharp in HalfConclusion shows that three
middle tetrahedra and two larger end tetrahedra can realize it in three
dimensions. HalfBridge checks the list of pairs. One common edge length
cannot work.

For five congruent regular tetrahedra with no corner shared by three,
at most seven pairs can share a corner. The upper bound counts pairs
regardless of how many corners a pair shares. HalfSeven supplies an
example with seven contacts and no other intersections. Start with
theorem maximum in that module. HalfPattern defines the sites and
assumptions used by the proofs.

Other questions use different models.

- Counts distinguishes vertex counts for three triangular grid families.
  Cover shows that the fourteen cube and octahedron directions meet a
  cosine threshold of four fifths everywhere on the unit sphere. The
  twelve icosahedral directions miss a specific direction at that threshold.
- Crossings finds 97 axes from 25 specified circle normals, counting
  opposite directions together. Of these, 72 are additional axes.
- Inventory shows that forgetting which edge has which length can give
  three different volume scores for the same inventory. The best estimate
  under worst absolute error is 8 with error 2 in the scaled squared units.
- Coupler counts 43 classes for eight binary signs under the specified
  rotations. Fold proves six disks are necessary and sufficient to cover
  the twelve edge locations once in its two-arc model. These counts omit
  material thickness and physical folding constraints.

## Sources and use

The questions come from James P. Carse, *Finite and Infinite Games*
(including sections 43, 75-78, 98 and 101), R. Buckminster Fuller,
*Synergetics* (000.129, 224.40 and 937.21) and *Synergetics 2*
(987.133-137 and 1132.12), and Amy C. Edmondson, *A Fuller Explanation*
(chapters 13, 14 and 16). See Cover for the related configuration in
Fowler, Tarnai and Gaspar (2002), page 2281, item (xii).

This directory combines the twelve original Readings/Proofs modules and
fourteen Readings/Placement modules unchanged. The single filename change
is Fuller.lean to HalfSource.lean, following the earlier placement check
and avoiding a module name conflict. HalfBridge refers to the original
layout in its opening comment.

Use this directory as a Lean source root. The target is Lean 4.28.0 with
matching Mathlib. The [companion Carse files](../cooperation/README.md)
supply Carse.Cooperation, Carse.Counterexamples, Carse.Foundations and
Carse.Reading. The lab's Synergetics library supplies CoxeterCircles,
Goldberg and RationalSpace under the Synergetics prefix. The following
twelve entry modules together import the remaining fourteen.

    Continuing Counts Coupler Cover Crossings Fold HalfBridge HalfSeven
    Inventory Roster Settlement Voice

The original placement check recorded all fourteen placement modules
and HalfSource, with reports on the axioms of 80 results and seven rejected controls.
That check covers only those fifteen files. Use the [companion proof
check](../README.md#reproduce-the-proof-checks) to verify all 26 together
with their dependencies.
