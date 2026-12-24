# When can people act on the information they have?

Suppose two routes exist, but one is blocked. Someone must choose before
learning which one failed. A working route in each situation may still
leave the traveler stranded. [Departure.lean](Departure.lean) gives the
example in `disjointFailsBlind`. [Retry.lean](Frontier/Retry.lean) asks
what changes when a failed attempt leaves time to try again.

[Survival.lean](Frontier/Survival.lean) gives a general test. For every
report, find a response that works in all the situations consistent with
it. [ExitRecords.lean](ExitRecords.lean) applies the test to incomplete
records. The guarantees depend on the stated sets of possible failures
and on what each decision maker can observe.

Resources impose a separate limit. In [FloorGap.lean](FloorGap.lean),
two individual claims of 40 each leave at most 20 out of 100 for the
third person. Checking only the pair's claim of 40 would suggest 60.
The example is an allocation problem. It makes no empirical prediction
about what people will demand or accept.

## A four-date example

From the [four_dates](four_dates/assessment.py) directory, run these
commands with Python 3.11 or later. They use only local code and the
standard library.

    python -E -S -B assessment.py
    python -E -S -B outside_support.py

[The game](four_dates/game.py) gives three groups invented incomes,
costs and contest odds. A bid avoids the charge collected during peace.
The first script calculates the smallest margin for each coalition over
the four dates and again for the final date alone. Its group numbers
1 through 7 mean A, B, AB, C, AC, BC and ABC. Match by name in
[Assessment.lean](Assessment.lean), where C appears before AB.

Given those two sets of seven numbers, Lean proves exactly which
nonnegative totals can be split into nonnegative charges while every
coalition strictly prefers peace. The total must be below 63/16 over
the whole route or below 377/60 when checking only the last date.
Equality fails. The numbers enter Lean as constants. The proof does
not verify Python or derive the constants from the game.

Expect `ASSESSMENT_OK`, 131 cover tests and 40 strict passes among 216
sample fee vectors. The second script checks a separate intervention
example at date two. It checks all seven coalitions and prints budgets
`1 0 3 1 2`. In [Revision.lean](Revision.lean), `earlySupport` proves
the leading owner's strict cutoff of 13/46 at budget one given the
three stated margins. Neither example estimates real behavior.

## Reading the source

Use Lean and Mathlib 4.28.0. Keep this directory on the module path
alongside the [Carse library](../cooperation/README.md). Compile modules
separately. [Decline.lean](Decline.lean) repeats two small Carse examples
locally and cannot share a combined import with the originals.
[FullerBridge.lean](FullerBridge.lean) also imports the lab's existing
`Synergy` module from `research/fuller`. Its decision rule is an added
assumption. The source names `ResponderRegret` and `SettlementInformation`
distinguish these files from other examples in the collection. Lean
declarations keep their original namespaces.
