# What does the price order prove?

Take a fixed menu. A setting specifies a time scale, a state scale and
a positive step count. Each bill gives a known whole-number price.
One check reveals an accuracy pass or failure shared by all bills.
Each unseen outcome can vary independently.

## Smallest sufficient set

On each bill include every setting at or below the cheapest passing
price, including failures tied at that price. Take the union across
bills. If no setting passes, a requested bill needs the entire menu.
With no bills requested the empty set suffices.

Pick an unseen included setting. One possible completion passes it.
Another fails just that setting. It wins under at least one bill in
the first completion and disappears in the second. No setting strictly
above every winning price can affect a list. That makes the union the
unique least set sufficient to identify **all cheapest passers**.

## How to find it

1. Choose an unseen setting if every cheaper one on at least one bill
   is already known to fail. Never pay twice for the same key.
2. Finish the first passing price group on that bill. Share the
   results with all other bills.
3. Stop when no such setting remains on any bill.

With infinitely many settings, even one passing price might have
infinitely many ties. In the experiment each bill has finitely many
increasing price sequences and an observed pass. Each sequence has
only finitely many entries through that price. The code merges those
sequences in order.

## What Lean checks

In [PriceEvidence.lean](PriceEvidence.lean), Knows quantifies over
every completion agreeing with the observations.

- exactCertificate proves the least-set statement. Natural prices
  guarantee an attained minimum when a passer exists.
- noWaste, observable and stopIff relate the online step to the unknown
  outcomes. No information from the future is needed for that step.
- exactRun states that a completed run has no duplicates and asks
  exactly the still missing questions in the required union.
- budget, shortest and fits connect a finite sufficient list of additional
  observations to a run within that many queries. Even a rival list
  chosen in hindsight cannot be shorter. Run is a mathematical relation.
  Finding the next key in an arbitrary infinite representation would
  need extra structure.

This minimizes additional distinct checks for complete winner identities
when a finite certificate exists. Known links between solves, accepting
a probability of error or asking for one minimum price change the
question. The proof covers neither elapsed time nor the reliability of
physical measurements.

## When the final bill depends on the first answers

Suppose a third bill is calculated after learning the original lists.
A change to the hidden pass bits might change that bill too. The
extra assumption is precise. As long as the original lists stay the
same, this new bill must assign the same cost to every setting.

[Adaptive.lean](Adaptive.lean) compares possible worlds using the bill
recomputed in each world. The freeze theorem lets us use the actual
bill for the counting argument because we require every original answer
as well. The joint certificate is the union of the original price sets
and the inclusive set for the new bill. If a finite list of checks
would settle all answers, phaseBudget shows that every legal sequence
of the two phases finishes within its length. First finish the original
lists, then compute the new bill and share all prior observations.

For two bills, compare each price times the cheapest passing price on
the other bill. Use the larger of those two products. Positive passing
minima make this equivalent to minimizing the worse proportional cost.
With no passer the choice is empty and ratios have no interpretation.
This bound applies to getting **all three complete lists**. Asking only
for the compromise can need fewer observations.

## Replay

Use Lean 4.28.0 through elan and Python 3.10 or later. Run the [checker](check.py)
from this folder. Expect PRICE_CERTIFICATES_OK, nine axiom reports and
rejection of two weakened statements.

    python -I -S -B check.py
    python -I -S -B check_adaptive.py

The [adaptive check](check_adaptive.py) expects ADAPTIVE_CERTIFICATES_OK,
nine further axiom reports and rejection of the two altered claims.
