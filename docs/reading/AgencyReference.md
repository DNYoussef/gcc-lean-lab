# What can a person actually do?

Start with [Agency and exit](AgencyAndExit.md) for the paper questions. Each entry links to its main theorem. Some also name companion results in the same file. Assumptions can change between models. Numbers belong to that example unless the sentence gives a general condition. The 52 entries below include the four Frontier files.

## Who can refuse or leave?

- [Joystick](../../studies/agency/Joystick.lean#L68) (`inversion`) Reversing both commands preserves two distinct responses while failing the user's control test.
- [Decline](../../studies/agency/Decline.lean#L62) (`sensorIff`) A controller reading both votes can honor both people's choices exactly when the sensor distinguishes the two worlds.
- [Meaning](../../studies/agency/Meaning.lean#L120) (`samePlant`) Two sponsorship arrangements can both match one device whose actual output is always false.
- [Departure](../../studies/agency/Departure.lean#L64) (`disjointFailsBlind`) Each outage leaves a live route in this example, yet no route works across both outages.
- [ExitRecords](../../studies/agency/ExitRecords.lean#L458) (`safe_policy_iff_common_action`) After fixed withdrawals and bounded errors in the remaining entries, safe routing is possible exactly when each record compatible with at least one world admits a route acceptable in every compatible world.
- [Retry](../../studies/agency/Frontier/Retry.lean#L43) (`sharedPort`) Any number of retries through one port can lose to a single fixed outage.
- [Bridges](../../studies/agency/Bridges.lean#L18) (`effectiveExit`) A schedule survives up to k port failures exactly when more than k distinct scheduled ports obey both commands.
- [Execution](../../studies/agency/Execution.lean#L66) (`fixedFails`) One targeted seat loss can defeat a named person's fixed assignment.
- [Horizon](../../studies/agency/Frontier/Horizon.lean#L55) (`infiniteIff`) With finitely many actions, surviving every finite horizon is equivalent to having an invariant region that keeps play alive.

## Who gets a seat when something fails?

- [Dispatch](../../studies/agency/Dispatch.lean#L318) (`oneLossIff`) With m public signals (m > 0), dispatch after at most one seat loss is possible exactly when each group's pool covers m requests per member at m-1 uses per seat.
- [Chances](../../studies/agency/Chances.lean#L245) (`lotteryIff`) For individual and whole-party avoidance quotas each at most m, a blind lottery over m tickets works exactly when every group's combined seat capacity under both caps covers m assignments per member.
- [Parties](../../studies/agency/Parties.lean#L257) (`partiesIff`) Give n people one private seat each and b > 0 shared seats. For r <= m and 1 <= g <= n, divide m-r by g with quotient q and remainder t. One list of m tickets can guarantee every group of at most g people at least r joint successes after any one seat loss exactly when `n*r <= b*min(m, n*q + t)`.
- [LocalSeat](../../studies/agency/LocalSeat.lean#L251) (`countSeats`) With one primary seat per person, s reserves and m available signals (m > 0), up to two seat failures can be covered exactly when there are at most s^m - s people.
- [Audit](../../studies/agency/Audit.lean#L328) (`optimalPairs`) Assume at least two more seats than people, with g positive and below the population. Give every nonempty group up to size g at least two spare seats in its pool. Testing all pairs within g+1 balanced classes certifies reassignment across these menus with the fewest tests of up to two losses.
- [Deadline](../../studies/agency/Deadline.lean#L176) (`exactCoverage`) On a finite calendar with u unchecked possibilities including the no-change option, m plans with at most r extra checks each can cover every possibility at least d times exactly if d <= m and u*d <= m*(r+1).
- [Freshness](../../studies/agency/Freshness.lean#L316) (`freshDistinction`) When possible error sets shrink with freshness, records separate exactly when some date's remaining disagreements outnumber both error budgets combined.

## What must observers learn to act together?

- [Continuance](../../studies/agency/Continuance.lean#L81) (`complementarity`) The two-bit disagreement question can be answered from the pair even though either bit alone fails.
- [Delayed](../../studies/agency/Delayed.lean#L89) (`twoParties`) Two interval reports allow agreement exactly when each tolerance covers its radius and the leftover tolerances cover the distance between centers.
- [Survival](../../studies/agency/Frontier/Survival.lean#L45) (`pairwiseFails`) Each of three worlds rules out a different action out of three. Every pair of worlds has a safe action, but an identical report in all three leaves no safe choice.
- [TripleCore](../../studies/agency/TripleCore.lean#L179) (`no_agreement`, with `distinct_records` and `pairwise`) In the three-state settlement, distinct pooled records and pairwise feasible splits still leave no local agreement at a quarter floor.
- [Messages](../../studies/agency/Messages.lean#L47) (`hypergraph`) For the two signers on lists of records, a message code works exactly when no list has just one message value.
- [MessageClasses](../../studies/agency/MessageClasses.lean#L47) (`coloring_iff`) In the finite row construction, agreement is possible exactly when at most q labels share each message.
- [Obstruction](../../studies/agency/Obstruction.lean#L68) (`failureIff`) With a finite nonempty action set, a failed code always has a finite incompatible group of labels carrying one message.
- [PathSeeds](../../studies/agency/PathSeeds.lean#L204) (`possible`) On a path with fixed endpoints and m >= 2 edges, allow a shared draw with up to r outcomes (r >= 1). If private draws are independent given that outcome, the least worst-edge failure probability is one divided by the smaller of m and 2r.
- [Temporal](../../studies/agency/Temporal.lean#L271) (`delayFails`, with `indexSeparate` and `delaySeparate`) Separate stage tests pass in both directions, yet the delayed report cannot reproduce the indexed answers online.
- [Substitution](../../studies/agency/Substitution.lean#L52) (`omittedLabel`) For a finite nonempty label set and finite actions, replacing the record that rules out its own label with a constant preserves every solvable task exactly when actions are fewer than labels.
- [Observers](../../studies/agency/Observers.lean#L168) (`erasures`) For the constructed Boolean observation pattern, resilience means the monotone adequacy test survives every permitted deletion.
- [FullerBridge](../../studies/agency/FullerBridge.lean#L35) (`viabilityThreshold`) In the model of two vacancy cases, a forecast from the archived reading can sustain play in both cases exactly for tolerances at least 35,925,282,264,300, whatever the delay.
- [Surprise](../../studies/agency/Surprise.lean#L81) (`preserveIff`) With nonnegative loss weights and cost, and error rates in [0,1], observing beats every blind mixture exactly when cost plus weighted errors falls below the smaller loss weight.

## Which settlements can people actually carry out?

- [FloorGap](../../studies/agency/FloorGap.lean#L23) (`floor_gap`, with `pair_passes` and `solos_fail`) In a unit budget, two individual claims of two fifths each rule out a quarter floor even though the pair ceiling allows it.
- [SettlementInformation](../../studies/agency/SettlementInformation.lean#L162) (`twoUninformed`) With 100 units in this example, B and C cannot distinguish the two worlds, so the largest payment guaranteed to C is 20.
- [Disclosure](../../studies/agency/Disclosure.lean#L57) (`strict_iff`) For unit budget, pair claims in [0,1] totaling above two and floor from zero to one minus the first claim, strict incentive is attainable exactly when payment plus avoided loss exceeds cost plus the three claims minus two.
- [DisclosureCaps](../../studies/agency/DisclosureCaps.lean#L15) (`strict_caps_iff`) Under the same claim and floor conditions, nonnegative movement caps from a common initial split add one test. The excess of total claims over two cannot exceed twice the smaller of the third cap and the sum of the other two.
- [UnequalCaps](../../studies/agency/UnequalCaps.lean#L34) (`unequal_preimage`) For a fixed total and nonnegative caps, a target box can be reached exactly when it is consistent and the starting split lies in its tightened, compensated expansion.
- [TransferPath](../../studies/agency/TransferPath.lean#L304) (`backward_exact`) For a fixed total on the transfer tree, the backward box contains exactly the starting splits admitting a policy.
- [Assessment](../../studies/agency/Assessment.lean#L153) (`routeLimit`) Given the stated route bounds, a nonnegative total can be split successfully exactly below 63/16.

## What must the fund pay and when?

- [Reserve](../../studies/agency/Frontier/Reserve.lean#L81) (`exactCapital`) When the current shock is visible before spending, the backward capital bound is necessary and sufficient for any finite list of years. The empty list requires nonnegative capital.
- [Linking](../../studies/agency/Linking.lean#L56) (`priceFloor`) The four-year schedule requires at least 20/3 units of capital per seat.
- [Liquid](../../studies/agency/Liquid.lean#L171) (`highReturn`) With one date and a rate of two, investing one unit costs one in total while an all-cash plan needs two.
- [Renewal](../../studies/agency/Renewal.lean#L301) (`revenue`) With at most 24 for opening capital and cash together and at least 20 in capital, funding every horizon is possible exactly when revenue on each recurring bad date rises by at least 5701/3000.
- [Capacity](../../studies/agency/Capacity.lean#L564) (`lostProtection`) Under the fixed numerical example, the safety gap stays positive exactly when the unprotected shock (1-q) times J is below 0.73.
- [Ownership](../../studies/agency/Ownership.lean#L143) (`permanentIff`) Starting at or above one with nonnegative multiplier and addition, the affine recurrence stays there exactly when the two coefficients sum to at least one.
- [Motivation](../../studies/agency/Motivation.lean#L95) (`overtake`) In this model, starting at zero with positive growth and deposits, the normalized balance reaches any positive target if the return factor is at least one plus the growth rate.
- [Financing](../../studies/agency/Financing.lean#L209) (`pairBlocks`) With nothing retained, the three-way test passes, but the pair fails its stay test even with 0.5 extra defense.

## Who decides and what changes the incentives?

- [Ballots](../../studies/agency/Ballots.lean#L185) (`sharedAmbiguous`) If both delegates rely on one service that can fail, the five-person report guarantees neither approval by at least three votes nor rejection.
- [Statute](../../studies/agency/Statute.lean#L693) (`voteAndFinance`) For any nonempty team, assume a ramp of five to seven settlement periods and a peak rate of at least 1/200. Passage and funding hold together exactly when services are split and the peak rate is below 373/6000.
- [Stewards](../../studies/agency/Stewards.lean#L298) (`conserved`) On a finite team, moving charges through a permutation preserves total credited gains even when attribution is imperfect.
- [Rebates](../../studies/agency/Rebates.lean#L117) (`changesMix`) The other sponsor bids the full target with probability one third without the rebate or one half with it, and otherwise bids zero. Both zero and the full target are then optimal replies. Switching the rebate rule at either fixed probability fails the test.
- [Flexible](../../studies/agency/Flexible.lean#L152) (`eightOrNine`) For a compact menu in [0,9] containing both endpoints, at cost 1/24 and starting quantity from 76 to 80, every best response keeps the total at most 80.
- [Participation](../../studies/agency/Participation.lean#L220) (`reversal`) For costs from 1/25 through 1/24, every reply in the (2,7) endgame stays below cutoff while a reply at eight exceeds it.
- [ResponderRegret](../../studies/agency/ResponderRegret.lean#L193) (`sharp`) In that (2,7) endgame, protection across the same cost range holds exactly for regret tolerance below 319/2947680.
- [Revision](../../studies/agency/Revision.lean#L597) (`resolution`) At parameter five, an equilibrium exists for every positive integer scale m. Each equilibrium meets or exceeds the 20m target exactly when six divides m.
