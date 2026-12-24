# Two answers to one equation

One midpoint step after squaring the state uses less modeled work. Ordinary coordinates use a smaller formula and need five steps. Even if a solver can choose any positive integer number of equal steps, these are exactly the two efficient choices in the model.

## What the solver is allowed to do

Start with state one at time one. The instantaneous rate is one eighth times the state raised to negative three fifths. Stop at time one and a half. The [reference proof](Physical.lean) constructs a positive solution and proves that every positive solution satisfying the stated regularity conditions ends at eleven tenths raised to five eighths.

Time and state each have ten allowed readings. They are the powers minus two, minus one, minus one half, one half, one, three halves, two, three and four, plus the natural logarithm. Apply explicit midpoint in the two selected readings, carrying the changed state between steps. Decode the final state on the positive branch. A candidate qualifies if the absolute relative error is at most one part per million. Treat all qualifying errors equally.

The linearizing state power eight fifths is absent from the list. Allowing that change makes this example a constant-rate equation with a direct inverse. Neither result below ranks that method, adaptive steps, or other integrators.

## Which costs matter?

The literal account charges operations for the original solver and counts the added conversion instructions. The reduced account simplifies the changed slope and charges for the whole resulting formula. These are two specified ways to count. Timing, machine precision and the shortest implementation are separate questions.

| Allowed steps | Calculation | Reduced work | Complete size | Literal work | Added size |
| --- | --- | ---: | ---: | ---: | ---: |
| Both menus | Squared state, one step | 13 | 4 | 49 | 9 |
| One, two, four, eight | Ordinary state, eight steps | 74 | 2 | 357 | 0 |
| All positive integers | Ordinary state, five steps | 47 | 2 | 225 | 0 |

In every row time stays ordinary. Within either menu and under either accounting convention, every other qualifying choice is worse on at least one cost than each listed winner for that menu. Every other qualifying choice is dominated by at least one of the pair.

## Follow the proof

1. [B109Menu](B109Menu.lean) and [B109](B109.lean) reduce the first claim about the 400 choices to 22 accuracy comparisons. Indices 223 and 228 pass. This alone leaves room for other efficient choices.
2. [Exhaustion](Exhaustion.lean) identifies 39 more decisions to rule those out in the literal account. [Capstone](Capstone.lean) and [Both](Both.lean) join the proofs. The remaining 339 accuracy outcomes are unrestricted. [Decision](Decision.lean) determines the best choice for every positive price on size.
3. The [unbounded count proof](EveryCount.lean) uses a new index, one hundred times the step count minus one hundred, plus ten times the time index and the state index. Both chart indices run from zero through nine. Only 72 accuracy decisions can affect the pair. [Reuse](Reuse.lean) carries over 58 old decisions. [AllCounts](AllCounts.lean) checks the 14 new ones. Index 57 means square once and 455 means ordinary five times. Work increases with step count for a fixed chart, with no change in formula size. The proof covers the whole tail without a numerical cutoff.

## Choosing one of the two

Charge one unit per operation, and choose a positive price for each unit of size. Below the listed break-even price, take the square. Above it, keep ordinary coordinates. Either choice minimizes the bill at equality.

| Steps | Reduced bill | Literal bill |
| --- | ---: | ---: |
| One, two, four, eight | 30.5 | 308 divided by 9 |
| All positive integers | 17 | 176 divided by 9 |

A size price of 32 favors different choices on the original grid. With every positive step count available, both accounts choose ordinary five. At price 18, the two accounts disagree again. See the precise statements of [EveryPrice](EveryPrice.lean) and [AllCounts](AllCounts.lean).

## What the checker sees

[Power-coordinate identities](Coordinates.lean), [logarithmic identities](LogCharts.lean) and [the stage domain](Domain.lean) explain the single steps. [Formula bindings](FormulaBindings.lean) check the second group of 39 indices by definitional equality. The core statements use explicit real endpoint formulas at the necessary indices. The surrounding Python implementation, the identification of program operations with the nominal bills, and correspondence to external implementations need separate checks. The checker does not certify floating-point execution.

Use Lean 4.28.0 and locally built Mathlib at commit 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Supply an existing package index with a packages array, each entry containing name and dir. Paths can be absolute or relative to the index. The local package check verifies the Git revision and uses the compiled dependencies it finds.

    python -I -B verify.py packages.json --check
    python -I -B verify.py packages.json

The first command checks the input files. The second compiles all sources in a clean temporary directory, audits the requested axiom reports, checks a sample, and rejects a substitution of 456 for 455. Look for B109_PINNED_OK. [Verifier](verify.py).
