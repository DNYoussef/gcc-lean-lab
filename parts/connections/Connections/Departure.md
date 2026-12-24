# Can the traveler skip the last test?

Two boards can publish a notice through separate relays. At most one
relay is down for the whole transfer. Import to the first board and
test whether an actual change reaches the public. If it works, stay.
If it fails, import to the other board. The failure has used up the
only possible outage. One test and two imports suffice. Without a test,
no plan guarantees departure even with two import slots. This last
claim follows by substituting one possible outage and zero tests
in [minimum](EffectiveDeparture.lean#L166) by hand.

## The general guarantee

[reduction in EffectiveDeparture.lean](EffectiveDeparture.lean#L97) proves an exact
criterion for deterministic strategies with separate import and test
budgets. A guarantee exists precisely when there is a list that

- fits the import budget,
- has at most one more entry than the test budget, and
- contains a working route in every allowed world.

One world fixes each route's usability throughout the transfer. A world
may specify many failed services. For example, a route works when all its
required services survive. The criterion requires no probabilities or
statistical independence. All listed routes must be available to attempt.
One attempt consumes one import slot and optionally one test. A failed
attempt leaves every route's usability unchanged but replaces any earlier
success. Stopping takes the latest result. Stopping before any attempt
fails. A probe reports only pass or failure, reliably. An untested import
ends the plan. The goal is to end on one working route. Proof of success
for a third party would be an additional requirement.

**From strategy to list.** Follow the failure branch at every test.
Include the final untested commitment if present. Even if some branches
cannot occur, the finite plan budgets every branch. Until a pass, a
world supplies exactly the failures on this path. If no listed route
works there, the strategy cannot win there. Theorems
[necessary](EffectiveDeparture.lean#L37) and [budget](EffectiveDeparture.lean#L51) give both facts.

**From list to strategy.** Test each entry except the last, stopping on
the first pass. If all tests fail, the coverage condition leaves the last
entry working. Theorems [retryFits](EffectiveDeparture.lean#L68) and [retryWins](EffectiveDeparture.lean#L82)
give the cost and success condition. This replacement preserves a
guarantee. It need not reproduce a given strategy's decisions.

## What counts as a backup?

If every route depends on just one provider, allow every fixed outage set
of at most k providers. The list works exactly when it reaches more than
k distinct providers. Otherwise all its providers can fail together.
Conversely, no allowed outage covers more than k providers. This is
[distinct](EffectiveDeparture.lean#L117). The [minimum](EffectiveDeparture.lean#L166)
theorem proves every winning strategy needs at least k probes and k plus
one import slots. Its failure list must contain more than k providers
and has at most one untested entry. Conversely, if k plus one distinct
providers are reachable, apply distinct and retryFits to a list trying
each once. This last sufficiency argument combines the two results by hand.

For two boards and one outage, [two](EffectiveDeparture.lean#L141)
proves sufficiency with separate relays. With a single shared relay,
[aliases](EffectiveDeparture.lean#L149) rules out every plan, whatever
the budget.

The [moving example](EffectiveDeparture.lean#L159) puts the first relay
down at the first attempt and the second relay down at the second. Each
time has only one outage, yet the retry plan fails. The statement uses the
route as its time index because this particular list tries each route
once in that order. This encoding would not model repeated visits.

Extra diagnostics can also change the answer. Imagine three worlds with
a different sole working board in each. If a failed first probe names
the working board, one probe and two imports suffice, although no pair
covers the three worlds. This last example is a reasoning check outside
the binary model.

## Relation to earlier public proofs

[Frontier.Retry.exactTest and Frontier.Retry.independent](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Frontier/Retry.lean#L17-L41)
count providers on a supplied schedule. See also the limits in
[Frontier.Retry.sharedPort and Frontier.Retry.moving](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Frontier/Retry.lean#L43-L55).
The condition in [Manuscript.faithful and Manuscript.effectiveExit](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Bridges.lean#L13-L26)
requires a service to return false on a false command and true on a
true command. We can include this requirement in the definition of a
working route. The extension here relates branching
plans to schedules with separate probe and import limits and permits
arbitrary shared dependencies through the world predicate. No result
establishes the reliability of an actual test or service.

Checked with Lean 4.28.0 and compiled Mathlib revision
8f9d9cff6bd728b17a24e163c9402775d9e6a365. From a configured project run

    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/EffectiveDeparture.lean
