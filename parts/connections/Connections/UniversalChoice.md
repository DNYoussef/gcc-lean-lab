# When priorities cannot change the answer

A setting wins under every positive integer price for error, work and
size exactly when it matches or beats every eligible rival in each
column. For a *unique* winner, also check that no other setting has
the same triple. A deterministic tie break can hide that distinction.

[The checked proof](UniversalChoice.lean) uses a list of eligible keys.
Choose the validity and accuracy gate before making the list. Record
three nonnegative integer losses for each key, smaller being better.
The setting itself must be in the list. Repeating a key does not create
a second identity.

## A test by hand

Find the minimum in each column. Look for keys appearing in all three
minimum sets. Every such key wins for every positive linear bill. If
the intersection is empty, no key has that guarantee.

To challenge a proposed universal winner, find a rival better in any
one column. Give that column a price of one plus the sum of the rival's
three losses, and price the other two at one each. The rival saves at
least one unit in the expensive column. Even if the proposed winner pays
nothing in the others, the saving outweighs all the rival's other costs.
This is the witness in [separate](UniversalChoice.lean). The reverse
direction follows by adding three ordered products. The statements
universal, tied and uniqueUniversal cover weak wins and ties.

For example A has losses 1, 5, 2 and B has 3, 2, 2. A saves two units of
error while spending three more units of work. The theorem switch gives
the exact condition. A wins or ties when twice the error price covers
three times the work price. With prices 1, 1, 1 the bills are 8 and 7.
With 3, 2, 1 both pay 15. With 2, 1, 1 they pay 9 and 10. Both settings
are undominated throughout. This pair illustrates a change of priority,
without claiming that every undominated point wins some linear bill.

## Limits

The Lean statements use integer prices. The same test works for all
positive real prices by ordinary arithmetic. Integer challenges remain
available, and a setting in all three minimum sets still minimizes every
aggregate that is strictly increasing in each loss. A restricted family of normalized scores, such
as minimizing the worst normalized loss before the sum, need not include
these challenges. Agreement under two chosen scales gives less evidence.

For a finite menu one can replace each column by the ranks of its
distinct levels starting at zero, keeping equal levels tied. This
preserves the universal test. A particular price ratio may have a
different meaning after ranking. If all errors below a floor receive
the same score, compare those recognized levels. Raw error differences
inside a tie are outside the guarantee. No equation, numerical accuracy,
runtime or measured census is certified by this lemma.

From the repository root using Lean 4.28.0 and Std, run

    lean -j1 -DwarningAsError=true parts/connections/Connections/UniversalChoice.lean
