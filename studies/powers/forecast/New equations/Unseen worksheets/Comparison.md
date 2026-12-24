# Comparison after the worksheet receipt

I recorded the worksheet at 22:14:13 UTC on December 23, 2026, then sent
its hash and choices before opening the prediction file. I checked the
seven projected counts with 55-digit decimal arithmetic and the state
scores with rational arithmetic. After release I compared the four entries
in Predictions.json with the unchanged worksheet.

| Task | Projected chart and steps | Literal price | Reduced price | Matched |
|---|---|---:|---:|---|
| U001 | 21 at 2 | 637 | 184 | Both |
| U065 | 45 at 3 | 393 | 127 | Both |
| U129 | 67 at 2 | 637 | 184 | Both |
| U192 | 77 at 14 | 1165 | 292 | Both |

All seven distinct candidate records agreed on chart, count and both
bills, including the unchosen settings. All eight final bill-specific
choices agreed. This checks an AI reading on four cases. I already knew
the pricing convention. It does not establish that a first-time reader
could derive the prices or that the nominations succeed in the solver.

## Clarifications for the pencil instructions

**Spell out pricing for changed clocks.** The worked example's clock is
ordinary. Its prices do not identify the charge for changing time. For
the power-only charts used here, add this text to the worksheet.

> Mark T as one for a changed clock and zero otherwise. Mark S the same
> way for state. Literal work is 5 + 44 N and wrapper size is 8 T + 9 S.
> For the simplified autonomous slope let B count its scalar operations
> after folding fixed constants and removing unit factors. The reduced
> work is 2 + 2 T + 2 S + N (5 + 2 B). Complete size is B + T + 2 S.
> Add 32 times the applicable size to work. These literal charges are for
> power maps. Use the separate log charges for logarithmic maps.

**Preserve precision until the ceiling.** The old plan's exact rational
instruction fits many unit-start cases. A fractional exponent of a nonunit
base can introduce an irrational number even without logs. A clearer rule
is to keep state-score comparisons exact, carry fractional powers and logs
at high precision, and check that rounding cannot move the root across an
integer before taking the ceiling. For U001 ordinary, 16.005279 needs 17.

**Resolve ties before dropping duplicates.** On U065 the leading score
ties exactly for one half and one. Prefer ordinary first. That makes the
shortlist one setting. This is distinct from a tie between projected bills.

## SHA-256 receipts

    Worksheet.md
    e66bc4dd797fbd10f156236360f6aa757cab39e655b5739943465ec219db0c7d
    Predictions.json
    8a7326783402d7ba53561e70870951177205c771cc5b1f5a87c641152bb07cbc
