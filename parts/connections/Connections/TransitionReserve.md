# When a later surplus comes too late

Both schedules bring in 54 units and need 54 units. Both fund the first
phase and balance at the end. One needs three units on hand at the start.
The other needs none. The only change is when a public fact is available.

## Four phases

Each phase faces a fresh allocation problem. A, B and C split that
phase's payout. Every pair claims five units, one individual claims five,
and the other two claim zero. The floors are zero for A and B and two for
C. No observation carries information about a later phase.

Without a report the same payment must work for any claimant, requiring
[15 units](RobustAgreement.lean#L86). With a truthful public answer to
"Is C the claimant?", [12 units](RobustAgreement.lean#L104) suffice
and are necessary for a budget that works for either answer. These are
the proved thresholds used by the two phase types.

Each schedule gets two reports. The late schedule uses them in phases
one and four. The early schedule moves the fourth report to phase two.
The gap is cumulative minimum payments minus cumulative inflows.
A negative entry means a surplus. Positive entries measure unmet need
without a reserve, even if the schedule would already have stopped.

| Phase | New funds | Late payment | Late gap | Early payment | Early gap |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 13 | 12 | -1 | 12 | -1 |
| 2 | 12 | 15 | 2 | 12 | -1 |
| 3 | 14 | 15 | 3 | 15 | 0 |
| 4 | 15 | 12 | 0 | 15 | 0 |

With no opening funds, the late schedule first fails in phase two.
Starting with two units gets through phase two but fails in phase three.
Starting with three leaves balances of four, one, zero and three.
[bottleneck](TransitionReserve.lean#L96) checks the late schedule.
[timing](TransitionReserve.lean#L102) proves the exact feasibility
threshold for both schedules at every real opening balance.

## A rule for any finite path

Include an initial gap of zero. Keep a running total of required payments
less incoming funds. The largest gap is the smallest one-time reserve.

- **Why necessary.** At the end of each phase the available money must
  cover all payments up to that point. Later income cannot cover an
  earlier shortfall.
- **Why sufficient.** Always pay the least allowed amount. The remaining
  balance is the initial reserve less the running gap. Every such balance
  is nonnegative. The least allowed payment must actually be attainable.

[allPrefixes](TransitionReserve.lean#L48) proves both directions.
[exactReserve](TransitionReserve.lean#L29) gives a backward calculation
too. Start from zero required at closing. Moving backward, add the
phase's minimum payment and subtract its inflow. Replace negative results
by zero at each step.

## What the calculation assumes

This is a constructed accounting example. Inflows are available before
payment, leftover funds carry at face value, and there is no borrowing.
Each phase's payment must be separately adequate. Earlier allocations
cannot offset later claims. Claims, reports and inflows are fixed
independently of earlier spending. Reports carry no modeled charge.
There is no claim about equilibrium, incentives or actual transition costs.

A [strict spending test](Funding.lean#L22) may leave its boundary
unattainable. Do not use that boundary as a minimum without another
argument. The earlier [exactCapital](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/agency/Frontier/Reserve.lean#L72-L82)
uses a different resource law with shocks and reinvestment. The running
gap here applies to a fixed sequence of independent payment requirements.

From the repository root with Lean 4.28.0 and the locked dependencies,
including Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365, run

    lake build Connections.RobustAgreement
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/TransitionReserve.lean
