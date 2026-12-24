# Which power counts toward a funding threshold?

Suppose one group has eight units of power and the rest have six.
At a spending level of one, the group strictly prefers peace if the
others resist. It prefers a bid if they stay neutral. The difference
comes from counting only the power that enters the contest.

## A single comparison

Measure payoffs relative to failure. Call the gain from success the
swing, and the advantage of peace over failure the gap. The bidder
compares the gap with the success probability times the swing. Here
the probability is the bidder's power divided by the sum of

- deployed power, including the bidder exactly once,
- a fixed base, and
- four times spending.

For a probability interpretation assume nonnegative bidder power no
larger than this sum. Hold the gap, swing, bidder power and base fixed
as spending or outside resistance changes. The [strict comparison](Funding.lean#L22)
requires a positive gap and a positive denominator.

Multiply bidder power by the swing, divide by the gap, then subtract
deployed power and the base. Divide what remains by four. Peace is
strictly preferred exactly when spending exceeds this cut. Equality
is a tie by the same multiplication. The numerical proof checks equality
at 19/9. A negative cut allows zero spending if the denominator is
positive there.

Removing outside resistance raises the cut by [one quarter of the
withdrawn power](Funding.lean#L40). With nonnegative outside resistance
the [disagreement interval](Funding.lean#L48) excludes the lower cut
and includes the upper cut. Throughout it, resistance gives a strict
preference for peace while neutrality gives either a tie or a preference
for the bid. When outside resistance is zero the interval is empty.

## Exact example

Use a base of four, a swing of 46 and a gap of 18. With resistance
the deployed power is 14. With neutrality it is eight. The [two cuts](Funding.lean#L59)
are 11/18 and 19/9, differing by six divided by four.

| Outside response | Spending | Weighted gain from bidding | Comparison with 18 |
| --- | ---: | ---: | --- |
| Resistance | 1 | 368/22 | Below |
| Neutrality | 1 | 23 | Above |
| Neutrality | 2 | 92/5 | Above |
| Neutrality | 19/9 | 18 | Equal |
| Neutrality | 3 | 46/3 | Below |

[The numerical proof](Funding.lean#L63) checks the first inequality and
the four neutral values. This is a constructed comparison for one bid.
There is no model here of funding sources, changing payoffs, multiple
rounds or strategic responses by outsiders.

## Relation to earlier proofs

[Statute.comparison](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Statute.lean#L39-L58)
clears a positive contest denominator to compare a specific offer
with gross continuation value less group size times relief.
[Sol.Coalition.threshold and Sol.Coalition.expansion](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/connected/Matching%20equations/Coalition.lean#L53-L64)
give a cutoff for a supplied success probability when the prize plus
the loss is positive, then compute how extra peaceful value changes
the surplus at fixed odds. In this example, changing deployed power
changes the success probability itself.

Use Lean 4.28.0 and compiled Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365. From a configured project run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/Funding.lean
