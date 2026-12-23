# Can a tetrahedron turn inside out?

Fuller's question has different answers for two endpoints and for the
motion between them. [FullerRevisit.lean](FullerRevisit.lean) checks a
specific reading in the namespace `Fuller.Revisit`. The definitions are
ours. They do not determine how a spring, rod or shell bends under load.

## The two endpoints

Fix one triangular face of the regular tetrahedron from Synergetics.
The three remaining bars have unit length. The existing Mite construction
gives a reflected apex. The new mirror_pair theorem shows these are the
only two possibilities. The mirror has the same distances to every point
of the base plane. One extra distance to any point outside that plane
distinguishes the two, by fourth_anchor.

What if readings are noisy? For each anchor the distance_gap theorem
computes the difference in normalized squared distances. The detect
theorem applies the observer library to these differences. Count the
anchors where the absolute difference exceeds twice that anchor's error
radius. This count must exceed the allowed erasures plus twice the allowed
corruptions. This is necessary and sufficient with a shared erasure mask
and separate fault allowances for the two hypotheses. Errors are measured
in normalized squared distance, not in length.

## The motion

- With all six bars fixed, even if all vertices move, a continuous path
  cannot take a positive initial orientation to a negative final one.
  The no_rigid_turn proof uses the six-edge volume formula and continuity.
  For the opposite sign change, swap the labels b and c throughout.
  This reverses the determinant sign and permutes the six constraints.
  The relabeling argument is given here in prose.
- With the triangular base clamped, allow the apex to cross the closed
  face. Permit each incident squared distance to decrease from one to a
  common lower limit, never exceeding one. The inversion_iff theorem
  proves the crossing to the mirror is possible exactly when that lower
  limit is at most one third. At least one apex-to-corner length must
  reach at most about 57.74 percent of its initial value. A straight
  route through the centroid attains the bound.
- A square pyramid also admits exactly two unit-bar apex positions with
  its base clamped. They cannot be joined continuously at fixed lengths.
  If incident squared distances may fall to one half, square_turn gives
  an explicit path through the center of its base. One half suffices here.
  No optimality is claimed for that threshold.

The comparison rules out uniqueness under a local pinned-apex reading.
It leaves open which systems Fuller called omnisymmetrical. It also
leaves open whole-surface eversion, collision restrictions, material
strain, load resistance and stability. The paths permit face crossing.

## Which angles agree?

The angle_readings theorem uses the reference tetrahedron and the two
face rays perpendicular to one common edge. Take the exterior angle to
be the supplement, reversing just one ray. The squared sine is eight
ninths in both cases. The cosines are one third and minus one third.
The sign resolves the ambiguity left by spread. This concerns a
dihedral convention. Viewing the same planar face from two sides is a
different operation.

## Source map

These are scoped readings of entries still marked Unmapped in the
consolidated Synergetics ledger at 04dafb7. The earlier review marked
three VAGUE. The fourth had a proposed repair.

| Ledger ID | Book location | What the model tests |
|---|---|---|
| syn1_02-C29 | Synergetics 1, section 232.01 | Passage through the opposite face. Fuller mentions coil springs. |
| syn1_06-C52 | Synergetics 1, sections 618.02 and 618.10 | Concentrated-load inversion. The text describes yielding rods and rubber joints. Only the endpoint geometry is tested. |
| explainer_04-C23 | A Fuller Explanation, Appendix D, item 7 | Local corner inversion and a comparison to a square pyramid. |
| syn1_03-C18 | Synergetics 1, section 402.01 | Interior and exterior angles under the supplement convention. |

Source checks used the local Fuller project, including `INDEX.tsv`, the
corresponding markdown claim entries in `ledger`, and the source
transcriptions in `text/syn1.txt` at lines 3902-3910, 16716-16727 and
7458-7462 and `text/explainer.txt` at lines 11078-11081.

## Still underspecified

- syn1_02-C26 needs a rule for counting the free boundary of a half-system.
- explainer_03-C28 needs the legal placements and symmetry action before
  counting distinct handed assemblies.
- syn1_07-C37 needs a failure law before a safety-factor change can imply
  any specific change in mass.
