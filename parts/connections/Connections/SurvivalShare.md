# What share can we promise before we know the game?

Each of two games permits the third member to receive anything from one
through five. Yet if all three payments must be settled before learning
which game applies, the third member can receive exactly two.

## The numbers

There are ten units to divide between A, B and C. A core allocation
pays out all ten. Each member receives at least their individual claim,
and each pair together receives at least its pair claim. We also require
at least one for C. All payments are real amounts.

| Game | A | B | C | AB | BC | AC |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 4 | 1 | 0 | 3 | 0 | 6 |
| Second | 1 | 4 | 0 | 3 | 6 | 0 |

In the first game pay A four, C three and B three. Reverse A and B in
the second game. Both work. But a single agreement must pay A and B at
least four each, leaving at most two for C. The AC and BC claims of six
must both hold too. Adding them counts C twice, so C must receive at
least two. The common allocation is four, four, two.

The AB claim alone suggests a ceiling of seven. Even though there is
a common core allocation, raising C's floor to three is impossible.
See [individual shares](SurvivalShare.lean#L110), [the common share](SurvivalShare.lean#L119)
and [the ceiling counterexample](SurvivalShare.lean#L132).

## Exact test for any nonempty family

Use one total and one survival floor across all games still compatible
with the information available. Choose C's payment before testing any
pairs. For each ordered pair of games, including a game paired with
itself, read the following claims from the specified games.

| Check | Required condition |
| --- | --- |
| Affordability | A in the first plus BC in the second fits the total. |
| Affordability | AC in the first plus B in the second fits the total. |
| Lower limits for C | At least the floor, C in the first, and AC in the first plus BC in the second minus the total. |
| Upper limits for C | At most the total less AB in the first, and the total less A in the first and B in the second. |

[The interval theorem](SurvivalShare.lean#L42) says these tests are
necessary and sufficient. If an affordability check fails there is no
solution. Otherwise intersect all the closed ranges, allowing an empty
intersection or one point.

The reason is that fixing C leaves just one free payment. A needs its own
claim and enough to meet AC after counting C. A cannot exceed the total
less BC or the amount left after C and B's individual claim. The table
compares every lower requirement for A with every upper limit, even
across different games. Pay A the least upper bound of its requirements
and B the remainder. This works even for infinitely many games because
every upper limit bounds the whole set of requirements.

Equivalently, [the pairs theorem](SurvivalShare.lean#L89) lets us look for
a common split separately for each pair. Each pair may initially use
different payments to A and B. The same promised payment to C must pass
every pair. Allowing the promise to vary with the pair removes the basis
for this conclusion.

## Scope and replay

For one game, [feasible_z_iff](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/RatchetAndCore.lean#L74-L77)
gives the possible payments to C, subject to two affordability checks.
[Core.floorIff and Core.common](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/cooperation/Carse/Core.lean#L60-L82)
test a floor for C and the existence of one allocation that works for
two games, respectively. Here we ask whether a specified payment to C
can be part of a single allocation for every game in a nonempty family.

The caller supplies the compatible games and all claims. No additional
sign, superadditivity or behavioral assumptions are imposed. The example
is constructed.

With Lean 4.28.0 and compiled Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365, run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/SurvivalShare.lean
