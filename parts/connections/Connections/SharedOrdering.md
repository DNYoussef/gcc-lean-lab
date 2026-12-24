# Can one ordering explain both recommendations?

An equation can change which tradeoff looks best. Can we still explain
the recommendations using a single score that sees only relative error,
work and formula size, with smaller values preferred?

This is a revealed-preference question. Treat choosing one option over
an available rival as evidence that the chosen option scores at least
as well. We allow ties. We also require that doing strictly better on
all three goals earns a strictly better score. Even this modest demand
rules out a common explanation for the following two choices.

## Four rows to check by hand

| Row | Question and key | Relative error | Work | Nodes |
| --- | --- | ---: | ---: | ---: |
| A, chosen | I001, 795 | 1.541173890099582e-08 | 32776 | 50 |
| B, available | I001, 11 | 6.415497386845194e-08 | 18434 | 30 |
| C, chosen | I004, 123 | 7.45841525610565e-08 | 26628 | 39 |
| D, available | I004, 682 | 4.326290371719486e-09 | 14340 | 41 |

Start with D. It beats A on all three goals. A must score at least
as well as B because A was chosen. B beats C on all three goals.
So D must score strictly better than C. Yet the second question chose
C with D still available.

The cross-question comparisons do not assume that D could solve A's
equation. They ask whether a single ordering of the three reported
numbers can explain both choices. A score depending on the question,
the feasible menu or another attribute falls outside this restriction.

[Better](SharedOrdering.lean#L74) requires all three inequalities to be
strict. Thus the contradiction also holds for any strictly Pareto-
preserving score, which must additionally reward improving one goal
without worsening the others. No particular formula or weighting is
assumed. [twoChoices](SharedOrdering.lean#L62) gives the comparison
argument in any linear score order. [comparisons](SharedOrdering.lean#L83)
and [fourRows](SharedOrdering.lean#L88) check the numerical instance.

## Exactly when can a finite record be explained?

Make one vertex per distinct observed triple. Merge duplicates across
menus if they must receive the same score. Draw two kinds of arrows.

- From each chosen triple to every available rival, draw a weak arrow.
- From a strictly better triple to a worse one, draw a strict arrow.
  For full Pareto preservation, include every comparison that improves
  at least one coordinate and worsens none, across all observed triples.

A common ranking exists exactly when no strict arrow lies on a cycle.
Weak cycles alone force ties. A chosen point is allowed to tie with an
unselected rival. If the recorded lists must contain every minimizer,
also draw strict arrows from chosen points to omitted rivals. A repeated
triple on opposite sides of such a comparison gives a strict loop.

[Fits](SharedOrdering.lean#L12) specifies the two kinds of constraint.
[Path](SharedOrdering.lean#L17) follows either kind, including zero
steps. [Consistent](SharedOrdering.lean#L21) rules out a return path
after a strict arrow. [necessary](SharedOrdering.lean#L24) follows
because scores cannot decrease along a path.

For the converse, give each vertex the number of vertices that can
reach it, including itself. Along any arrow every predecessor of the
start reaches the end too. Along a strict arrow the end itself is a
new predecessor, since it cannot reach the start. So the count rises
strictly. [represent](SharedOrdering.lean#L37) proves this finite
construction for arbitrary weak and strict relations. It supplies a
ranking on the specified vertices. It makes no prediction about new
points, smoothness or the numerical scale of preferences.

For the general order-extension result see Chambers and Echenique,
[Revealed Preference Theory, section 1.3, Theorem 1.5](https://assets.cambridge.org/97811070/87804/excerpt/9781107087804_excerpt.pdf#page=7).
Take their first relation to be the union of our arrows and their
second to be the strict arrows. In this finite setting the count
above supplies an integer score. The application here asks for
weak optimality of the observed selections. It allows further ties.

## Evidence and scope

The four rows come from two unpublished data tables of the author's,
one per question. The question labels identify the tables, and the keys
identify rows within them. They do not point to a public file. The numbers used here are all reproduced:
the decimals in the table above and the integers in the Lean file at
the lines linked below. A reader can check the comparisons from those
alone, but not the measurements behind them.

A separate Python check, also unpublished, applied the author's
ranking rule to the full list of settings for each question.
It selected A and C, with B and D on their respective frontiers.
Its score uses each question's own ranges, so a common
ordering is a different requirement.

All four errors are below the 1e-6 pass ceiling and above the 1e-13
floor. The comparisons hold for both raw and floored errors. The Lean
inputs [a795 and b11 and c123 and d682](SharedOrdering.lean#L78-L81)
multiply the displayed decimal errors by ten to the power 24 exactly.
The data lookup and menu ranking are separate checks. Lean verifies
the implications of the stated comparisons, without validating a
numerical solver or the measurements.

## Replay

Place the two files together in parts/connections/Connections of the
lab repository. From its root with Lean 4.28.0 and the Mathlib revision
pinned by lake-manifest.json (8f9d9cff6bd728b17a24e163c9402775d9e6a365), run

    lake build Mathlib.Data.Fintype.Basic Mathlib.Data.Finset.Card Mathlib.Logic.Relation
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/SharedOrdering.lean

For a negative control change B's size from 30 to 39 in a scratch
copy. Its strict improvement over C on size disappears, and the
comparisons proof fails.
