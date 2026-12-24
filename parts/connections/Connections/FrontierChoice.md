# What a frontier choice guarantees

When a card is on the passing frontier, improving one recognized loss
requires worsening a different one. This comparison applies against
every passing card in the menu, including cards left off the display.

## Which changes count?

First require physical validity and a raw relative error at or below
the tolerance. Then replace each smaller error by the error floor for
comparisons. The other two losses are modeled work and formula size.
All three are minimized. If no card passes, abstain.

The [passing](FrontierChoice.lean#L55) theorem gives an equivalence.
A passing card is on the frontier exactly when every passing competitor
obeys all three conditions below.

| If the competitor has | It must also have |
| --- | --- |
| Smaller floored error | More work or larger size |
| Less work | Larger floored error or larger size |
| Smaller size | Larger floored error or more work |

The reason is [tradeIff](FrontierChoice.lean#L17). A violation improves
one loss and does no worse on either other loss. That is precisely strict
dominance. This conclusion needs no weights and no balance rule.

Changing the card need not incur a loss. Two different settings can tie
on the whole recognized triple. In particular, a raw improvement from
one part in a hundred trillion to one part in a quadrillion is invisible
under a floor of one part in ten trillion if work and size stay the same
([floorTie](FrontierChoice.lean#L104)). The stronger claim that every
different card loses somewhere requires excluding all such aliases.
Passing the raw gate always comes first, even if the gate is tighter
than the floor.

## Why the finite frontier is enough

Every eligible card off the frontier has a strictly better frontier
[witness](FrontierChoice.lean#L65). Collect its strict dominators. This
finite set is nonempty. Pick an efficient member using
[existsPick](ChoiceBounds.lean#L75) and [efficient](ChoiceBounds.lean#L90). Any card dominating that
member would itself belong to the collection, a contradiction. This is
a certificate within the specified menu. A search that has only seen
part of the menu cannot simply treat its visited frontier as complete.

## What the balance rule adds

Among frontier identities, scale each loss to the unit interval using
its frontier minimum and maximum. Assign zero to a constant column.
The default uses logged error and work before scaling. The alternate
uses their unlogged values. Both use floored error and unlogged size.
Compare worst scaled loss, then sum of scaled losses, then work, size
and floored error. With the same scoring functions for every card, a
complete tie ([fullTie](FrontierChoice.lean#L91)) occurs exactly when all three
recognized losses agree. Keep every identity in that tie.

Worst loss alone can tie a dominated point. In the [worstAlone](FrontierChoice.lean#L111),
the normalized triples are (0,1,0), (1/2,1,0) and (1,0,0). Each has
worst loss one, yet the first beats the second. Worst followed by sum
already ensures efficiency with strictly increasing component scales
in exact arithmetic, as shown in ChoiceBounds. A constant column makes
no distinction. Selecting only on the precomputed frontier makes the
guarantee independent of any later tie breaking or rounding in scaling.

## A change of winner without a change of frontier

Here is an exact arithmetic example outside the Lean proof. Equal sizes
make their scaled scores zero. Use one ten-billionth as the error unit,
a tolerance of one part per million and a floor of one part in ten
trillion. Assume all four settings are valid.

| Card | Error units | Work | Logged worst | Unlogged worst |
| --- | ---: | ---: | ---: | ---: |
| A | 1 | 16 | 1 | 1 |
| B | 8 | 4 | 1/2 | 1/5 |
| C | 32 | 2 | 5/8 | 31/255 |
| D | 256 | 1 | 1 | 1 |

All four pass and trade lower error for more work. The logged columns
reduce to comparing exponents of two, since a common log base factor
cancels in normalization. B has scaled losses 3/8 and 1/2. C has 5/8
and 1/4. B wins by the logged rule. On the unlogged scale C wins.
Neither choice improves every objective.

## Replay and scope

The Lean proof concerns exact ordered losses. It does not check a sorting
implementation, floating-point evaluations, coverage of settings outside
the menu, or wall-clock speed. Modeled work and elapsed time are different
measurements. The [criterion](Forecast.lean#L45) in Forecast treats a separate
question about certifying omissions before all errors are measured.

Use Lean 4.28.0 and Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365. With the sibling module on
the project search path, run

    lake build Connections.ChoiceBounds
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/FrontierChoice.lean
