# Why eight sets of scales fall short

Suppose you want a small collection of scoring rules. Each rule uses
one strictly increasing scale per goal and minimizes the worst transformed
loss. A menu may use any one rule, even a rule picked in hindsight.
The chosen setting need only tie for best.

For the 18 menus below, even this freedom leaves eight rules too few.
The theorem [nine](NineScales.lean#L1146-L1150) is a lower bound.
A separate check on the author's unpublished data tables fits nine rules
to all 667 menus with a passing setting, 600 from the original 608 and 67
from the later 72. These include all 18 below, with I004 from the later
panel and the other 17 from the original. That numerical upper bound
is outside this proof and cannot be repeated from this page. The lower
bound uses only the included rows.

## What counts as a shared rule?

A color names one fixed triple of scales. Each setting has scored
relative error, work and nodes. Work counts scheduled operations and
nodes count the parts of a formula. Smaller is better on each.
[loss](NineScales.lean#L343) takes the maximum in a common
linear order. All menus using a color must use the same three functions
at the same levels. A rule that recomputes ranges for each menu need
not have this property.

[Allows](NineScales.lean#L348-L349) requires both rows to use levels in
the stated domains and the chosen maximum to be no higher than its
rival's. Each axis domain can consist of exactly the levels recorded
on that axis. Lean uses functions on natural numbers for lookup, but
requires strict increase only on those domains. Values elsewhere can
be filled arbitrarily and are never compared. The output order can
contain real values. No interpolation or extrapolation is needed.

## Two menus that cannot share a color

Use D008 key 66 against 11, and Q001 key 795 against 24. Look at the
largest value in each column across the two scored selections.
They are D008's scored error of 6.4008539856257106e-9, D008's 68 nodes
and Q001's work of 30,728. Call the largest of their transformed
values M.

1. D008 rival 11 has error 5.371903640482465e-9, 47 nodes and work
   of 28,674. Each is strictly below its column limit. Its maximum
   must be below M, so D008's selected error and node scores must
   both be below M too.
2. Q001 rival 24 has error 9.778795400121825e-10, 68 nodes and work
   of 28,675. Its node count ties the limit. We already know that
   level scores below M. Its other losses are strictly below their
   limits. So Q001's selected work score must also be below M.

This leaves all three defining values strictly below their own maximum.
[block](NineScales.lean#L373-L399) checks this argument for any order
of axes, allowing equality only on axes already eliminated.
[exclusions](NineScales.lean#L473-L1143) applies it to every listed
pair and triple. Each application checks the axis order and nine
integer comparisons.

## Why the 93 listed pairs alone miss the obstruction

[Pairs](NineScales.lean#L32-L125) lists 93 pairs that must receive
different colors. [Triples](NineScales.lean#L128-L130) lists two triples
whose members cannot all share one color. The explicit assignment
[weak](NineScales.lean#L133-L151) passes all 93 pairs by
[pairModel](NineScales.lean#L153). It fails the triple test by
[modelBreaks](NineScales.lean#L156). Passing just these pair tests
does not establish feasible scales.

Follow [noEight](NineScales.lean#L161-L332) by naming the eight
colors after eight mutually incompatible menus. These are R022,
R104, R008, Q132, D106, D035, D136 and Q001.

- The pair constraints force Q044 into Q132's color, Q009 into R008,
  R061 into Q132 and I004 into R008.
- The triple Q044, R026, R061 rules out Q132 for R026. The pair
  I004, R160 rules out R008 for R160. Combined with the other pairs,
  R026 and R160 must take R022 and R104 in some order.
- The triple I004, P103, R008 excludes R008 for P103. P103's pairs
  exclude R022, R104, Q001 and, through R061, Q132.
- D008, D124 and P073 each conflict with R008 and Q001. Their
  conflicts with R026, R160 and R061 also exclude R022, R104 and
  Q132. That leaves D106, D035 and D136 for these three and P103.
  The four are mutually incompatible. Three colors cannot accommodate
  them.

## Check the inputs

The table identifies the 18 [chosen](NineScales.lean#L402-L420) rows
and all 47 rival comparisons in [Explains](NineScales.lean#L423-L470).
Line numbers refer to the accompanying Lean source. A field such as
hD008_11 means menu D008, rival key 11.

| Menu | Chosen key | Line | Rival keys | Lines |
| --- | ---: | ---: | --- | --- |
| D008 | 66 | 418 | 11, 94, 123 | 424-426 |
| D035 | 37 | 408 | 10, 51, 52, 79 | 427-430 |
| D106 | 163 | 407 | 10, 24, 121, 122 | 431-434 |
| D124 | 122 | 419 | 10, 11 | 435-436 |
| D136 | 122 | 409 | 52, 457 | 437-438 |
| I004 | 123 | 414 | 11, 12, 682, 683 | 439-442 |
| P073 | 682 | 420 | 10, 11, 12 | 443-445 |
| P103 | 12 | 415 | 11, 683, 795 | 446-448 |
| Q001 | 795 | 410 | 11, 12, 24 | 449-451 |
| Q009 | 11 | 412 | 123, 682, 683 | 452-454 |
| Q044 | 683 | 411 | 66, 123, 459 | 455-457 |
| Q132 | 123 | 406 | 11, 12, 234 | 458-460 |
| R008 | 2 | 405 | 3 | 461 |
| R022 | 17 | 403 | 2, 25 | 462-463 |
| R026 | 327 | 416 | 71, 135 | 464-465 |
| R061 | 199 | 413 | 245, 503 | 466-467 |
| R104 | 313 | 404 | 2, 89 | 468-469 |
| R160 | 4 | 417 | 5 | 470 |

Lean checks the integer inequalities used to show the 47 comparisons
cannot hold together under eight rules. Satisfiability with more rules
has a separate quick check. On each axis subtract the chosen row's
integer from the input, using signed integers. This gives one strictly
increasing triple of scales per menu. Each pick scores zero. Every
listed rival has at least one coordinate at least as high as the
pick's, so its maximum is at least zero. This check uses 18 rules.
Adding more menus or rivals cannot weaken the lower bound.

## Which records were checked outside Lean?

The 65 rows used here come from unpublished data tables of the author's.
All of them are reproduced in the Lean source at the lines listed above.
The full tables, the scoring program and the nine-rule assignment are not
published, so a reader cannot repeat the checks described in this section.

A separate replay looked up the integer key in each menu's table and
checked balanced choices and frontier membership with the scoring
program. Valid rows pass if raw relative error is at most 1e-6. For the
listed rows, it raised errors below 1e-13 to 1e-13, then multiplied that
decimal exactly by ten to the power 30. The remaining columns give work
and nodes. Lean does not verify this extraction, the solver or the
original ranking.

## Earlier work

Gil Kalai, Ariel Rubinstein and Ran Spiegler,
[Rationalizing Choice Functions by Multiple Rationales](https://doi.org/10.1111/1468-0262.00382),
Econometrica 70(6), 2002, pp. 2481-2488, ask how few strict orders
explain a set of choices when each menu may use any one of them
(section 1, pp. 2481-2482). The count here is of the same kind, but it
answers a different question and does not use their results. They
suppose the choice is known for each nonempty menu that N alternatives
allow, and any strict order may serve. When N is at least two, N - 1
orders always suffice (Proposition 1, p. 2483), and the share of choice
functions that need fewer tends to zero as N grows (Proposition 2,
p. 2483).

Here only 47 comparisons from 18 menus are used, a pick may tie, and every
rule must be the maximum of three increasing scales. The last condition
carries the proof. A separate check of the listed rows, outside Lean,
shows that no pick has the same three losses as any listed rival. So a
single order free to rank the 18 picks first would meet all 47
comparisons.

## Replay

From the repository root with the pinned Lean 4.28.0 environment, run

    lake build Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Fin Mathlib.Order.Monotone.Basic
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/NineScales.lean

For a negative control in a scratch copy, change the node count for
rival hR008_3 from 23 to 37. A strict node comparison fails in
exclusions. For a second control append these two lines to a fresh copy.

    open Connections.NineScales
    example : Triples weak := by constructor <;> decide

The first triple is monochromatic, so the attempted proof must fail.
