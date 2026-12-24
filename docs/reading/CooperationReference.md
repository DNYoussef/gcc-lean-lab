# Cooperation by question

Start with the decision you need to make. For example, the first two
entries distinguish knowing the answer from finding an action that works
when the answer is uncertain. For a proposed split, compare the two
entries on C's share before treating a minimum as an exact payment.

Each link opens a named Lean result. Read the definitions in that file
and the modules it imports for the assumptions. The [collection entry point](../../studies/cooperation/Carse.lean#L1-L23)
imports all 23 modules. It adds no theorem of its own.

## What can we decide from a report?

- **Recovering an answer** [`unique_iff`](../../studies/cooperation/Carse/Channel.lean#L108)
  With a nonempty answer set, a rule can recover the target exactly
  when, for every report, all worlds that can produce it agree on the
  target. A world may produce several reports.

- **Finding an action** [`commonAction`](../../studies/cooperation/Carse/Communication.lean#L125)
  Two worlds may require different answers yet permit a common action. A rule
  exists exactly when each report admits an action allowed in every compatible
  world. Finding it may still be hard.

- **Predicting the next state** [`no_exact_predictor`](../../studies/cooperation/Carse/TigerDeterrence.lean#L36)
  For two possible states, the same observation and the same action lead to
  different next states. A predictor using only that observation must fail
  somewhere.

- **Naming one of two candidates** [`pair_cost`](../../studies/cooperation/Carse/Clarification.lean#L187)
  Imagine 256 names. The receiver sees two candidates. A sender who knows the
  right name but cannot see the pair needs eight bits to cover every possible
  pair. This is the power-of-two case with exact recovery.

- **Comparing private bits** [`noPrivateParity`](../../studies/cooperation/Carse/Cooperation.lean#L65)
  Two readers each see one bit. Together they recover the pair
  ([`pooled`](../../studies/cooperation/Carse/Cooperation.lean#L62))
  and can tell whether the bits differ. They cannot both always answer
  alone. The proof gives the first reader the same bit in 00 and 01,
  which require different answers.

- **Calibrating a network** [`oneAnchorPerComponent`](../../studies/cooperation/Carse/SharedMeaning.lean#L62)
  Suppose each link tells whether two binary labels differ. These comparisons
  and known labels determine the entire labeling exactly when every connected
  component has at least one known label.

## When does new evidence change the choice?

- **A report that leaves the decision unchanged** [`informative_fixed_decision`](../../studies/cooperation/Carse/Evidence.lean#L49)
  A starting chance of one in ten changes to one in seven or two in 29 after a
  report. Both remain below half. A strict majority rule keeps the same
  decision despite positive information.

- **Acting on a reconstruction** [`translatedImplementable`](../../studies/cooperation/Carse/Translation.lean#L30)
  With finite outcomes and utilities between zero and one, each reader can
  recover the preferred binary choice if their reconstruction satisfies the
  support and divergence bounds and the true utility gap exceeds twice the
  error allowance.

- **The cost of a tie** [`tie_attained`](../../studies/cooperation/Carse/Resilience.lean#L26)
  Two changes sum to the score gap. Each costs its square divided by a
  positive resistance. [`series_bound`](../../studies/cooperation/Carse/Resilience.lean#L19)
  puts the total cost at or above the squared gap divided by the sum of
  the resistances. Splitting the gap in proportion to them attains that bound.

## What can an agreement guarantee?

- **One unanimous verdict** [`verdictUnique`](../../studies/cooperation/Carse/Reading.lean#L12)
  On a nonempty eligible roster, unanimity fixes one ballot value. That value
  can itself name several people.

- **A next stage** [`everLarger`](../../studies/cooperation/Carse/Foundations.lean#L114)
  For stages numbered by natural numbers, any two have a common continuation
  and every stage admits a strictly later one. This example says nothing about
  whether anyone will continue.

- **A unique fixed point** [`uniqueFixed`](../../studies/cooperation/Carse/Politics.lean#L10)
  A continuous, nonincreasing rule mapping the unit interval into itself has
  exactly one fixed point. Try replacing each value by one minus that
  value. Starting at zero gives alternating zeros and ones.

- **An unobserved gain** [`unobserved`](../../studies/cooperation/Carse/Treaty.lean#L115)
  Holding the other players to their prescribed behavior, a positive immediate
  gain and zero probability of detection defeat the deterrence inequality for
  every discount factor strictly between zero and one.

## Who still has a choice?

- **Staying within a boundary** [`corrigible_avoids_catastrophe`](../../studies/cooperation/Carse/Alignment.lean#L45)
  Starting inside the declared safe set avoids catastrophe if each branch
  preserves that set where used and catastrophe is excluded there. The model
  assumes both preservation guarantees.

- **Losing freedom** [`stasisBox_destroys_freedom`](../../studies/cooperation/Carse/Counterexamples.lean#L39)
  In the specified stasis example the human freedom flag is false from step
  one onward. Yet the trajectory
  [stays in the safe set](../../studies/cooperation/Carse/Counterexamples.lean#L29).

- **A switch that does nothing** [`joystickRejected`](../../studies/cooperation/Carse/Alignment_v2.lean#L317)
  Hold the time horizon, other reply and noise fixed. One setting where both
  replies give the same answer defeats this model's demand for control under
  every setting.

- **The other person's control** [`bystander`](../../studies/cooperation/Carse/Limits.lean#L40)
  In a two-person example only one person's reply controls the outcome. The
  particular transition fails the options test, which also checks the other
  person's prior control and permission.

## Can a proposed split satisfy everyone?

- **Raising a minimum** [`floorIff`](../../studies/cooperation/Carse/Core.lean#L60)
  Suppose the original three-person split is feasible. A new minimum for C
  must fit both what remains after the joint claim of A and B and what remains
  after their two individual claims. Together these checks suffice by
  [`feasible`](../../studies/cooperation/Carse/Core.lean#L31), which connects
  the inequalities to the existence of a split.

- **Fixing an exact share** [`ceiling_is_insufficient`](../../studies/cooperation/Carse/RatchetAndCore.lean#L101)
  With one unit to divide, C can receive 0.20 in a valid split. A proposed
  0.15 falls between the individual minimum of 0.10 and the ceiling of 0.30,
  yet the other pair claims rule it out. A minimum and an exact assignment are
  different requests.

## Would anyone gain by leaving?

- **Leaving together** [`grandDeterred`](../../studies/cooperation/Carse/Coalitions.lean#L40)
  For equal peers in one contest, suppose departure retains none of the shared
  benefit and losses are nonnegative. If the benefit exceeds each peer's share
  of the deduction, even a certain win by the entire group pays less than
  staying.

- **The missing group size** [`otherSizesInsufficient`](../../studies/cooperation/Carse/CoalitionEvidence.lean#L77)
  For the four-person contest, knowing whether groups of one, two and four
  lose by leaving cannot determine whether every size loses. The missing
  comparison is size three.

- **A change of scale** [`scale_eight_no_tithe`](../../studies/cooperation/Carse/Expansion.lean#L46)
  In this cubic contest with scale eight and zero retention, every share from
  zero to one lies strictly below the cutoff for the specified deviation.
  Other contests can have different cutoffs.

- **Comparing two payoffs** [`hedonic_bribe_collapse`](../../studies/cooperation/Carse/GuardianSwarm.lean#L32)
  Under the stated payoff rule with valid probabilities, suppose the
  alternative payment including the bribe matches or exceeds both joining
  outcomes before costs. Any positive joining cost then makes defection pay
  more. This is an individual comparison.
