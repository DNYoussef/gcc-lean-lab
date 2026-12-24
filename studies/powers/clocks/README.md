# Does offering more clocks improve a prediction?

Two more literal-price hits in 96 trips. No gains or losses on the
reduced bill. Neither method abstained. Both missed the accuracy limit
once, on V061. The shortlist expanded from 192 to 544 proposed settings.

This study changes the coefficients and trip lengths within a familiar
family of positive power laws. The 96 trips cover 48 laws in both
directions. These are related examples. They give no estimate of a
person's success rate or of transfer to another equation family.

## Rule and score

The baseline uses the clock that removes explicit time from the slope.
The [extension](Clock%20choices/clocks.py) also tries log time and half
the baseline time exponent when distinct and available. It keeps the same
state options and estimates steps from the leading error. Both methods
choose separately under each bill before seeing numerical scores.

A passing setting must reach one part per million relative endpoint error
in both explicit midpoint implementations. The bill is modeled work plus
32 per unit of formula size for the chosen solve. Literal charges for
the coordinate changes. Reduced uses `autonomous_package`, which skips
five time-stage operations per step when the slope no longer uses time.
The bill excludes the cost of producing the shortlist and checking it.

| Method and bill | Pass | Minimum price | Winning chart on list | Strict on raw scores |
| --- | ---: | ---: | ---: | ---: |
| Baseline literal | 95 | 68 | 70 | 86 |
| Extended literal | 95 | 70 | 72 | 87 |
| Baseline reduced | 95 | 93 | 96 | 96 |
| Extended reduced | 95 | 93 | 96 | 96 |

All counts are out of 96. A hit includes any tie. Baseline hit both bills
on 68 trips and the extension on 70. The two gains were V018 and V063.
On this grid, whenever a winning clock was proposed, a winning clock and
state pair was also proposed. That pair still needs the right step count
and must be selected. The field `state_possible` in the
[comparison](More%20clocks/Comparison.csv) tests the complete chart pair.

## What the two proofs establish

[AllCount](All%20count%20proof/AllCount.lean) gives a way to check all
positive step counts. For each chart, a tested prefix must contain a pass
or have its first omitted count strictly beaten by a tested passing setting.
A positive work increment then rules out every later count. An equal bill
at the cutoff can hide a tie. Accuracy need not improve with step count.

Strict means every other valid setting loses on at least one of work,
size or raw error. Use the worse error of the two implementations. A first
pass does not settle raw error. The second part of AllCount limits the
comparison to rivals with no greater work or size.

[PriceBridge](Price%20bridge/PriceBridge.lean) shows that at a positive
size price a passing minimum fails this strict test exactly when a
different minimum has equal work, equal size and no larger error. V016
has two literal minima, charts 7 and 49 at two steps, both costing 637.
The [physical check](Price%20bridge/v016.py) puts their errors near
0.821 and 0.678 parts per million respectively. Chart 49 improves on
chart 7 at the same resources. A unique price minimum is strict.

Lean checks the general implications. The numerical checkers handle
the applicability of the hypotheses and the recorded binary64 values.
See the [minimum lists](Clock%20pricing%20review/Minima.csv) and
[raw comparisons](Clock%20pricing%20review/Choices.csv).

## Offline replay

From this directory, use CPython 3.10.21 with assertions enabled.
See the [reference Windows build](../README.md#reference-python-build).
Preserve file bytes and the surrounding studies tree.

    python -I -S -B verify.py --inputs
    python -I -S -B verify.py

The [manifest](Files.csv) pins local sources and the shared copies in
`studies/powers/forecast/New equations` and `studies/tradeoffs/Proof`.
The runner builds the original layout only in a temporary directory.
For a detached copy append `--studies PATH_TO_STUDIES` to each command.

Keep the full tree even for `--inputs`. The verifier checks the manifest
files, including outcomes, before and after the run. Only the forecast
subprocess works without the outcomes. It regenerates the 96 inputs
and predictions, as well as the [public-edition inventory](More%20clocks/Frozen.txt).
The [plan](More%20clocks/Plan.md) records intended roles and stopping rules.
The original freeze covers the rule and selected sources. It excludes
the later scoring driver and outcomes. Packaging pins those too. Hashes
cannot establish the date of the freeze or independent review.

The second command repeats that check, reproduces 33,182 paired settings,
checks rational reference bounds and the ordering of errors, and audits
192 minimum lists and 384 decisions. It must reject a missing V016 tie
and reversed physical errors. Look for `CLOCK_STUDY_OK`. The 33,182
settings include 544 nominations, 14,486 additional first-pass checks,
16,127 pricing checks and 2,025 further raw comparisons.

## Rebuild proofs separately

Use an already installed Lean 4.28.0 through elan. The first command
needs only the Lean standard library. The second repeats that build and
also needs Git, a local JSON package index and compiled Mathlib at
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The index must contain a
packages array with name and dir fields. Relative paths start at the
index directory. Each library must already have its Lean build products.

    python -I -S -B verify.py --all-count
    python -I -S -B verify.py --proofs PATH_TO_PACKAGE_INDEX

Expect `CLOCK_ALL_COUNT_OK` or `CLOCK_PROOFS_OK`. Both proof runners
work on clean copies. They reject weakened bounds, and the bridge also
tests false claims about zero size price and a tie across resources.

The public-edition checksums cover the distributed plan. The [edition note](../Public%20edition.md) records which planning text was removed and gives the original checksums.
