# Power equations | A guide to 70 proof files

Start with the change of variables, then check that the new coordinates
stay legal. Only then ask whether an accurate answer earns its cost.
Each entry points to one declaration in the public lab. Labels give the
file stem and declaration name, which can differ from the full Lean name.
An example label marks an anonymous check. These are
mathematical results with hypotheses, including conditional tests and
counterexamples. They give no wall-clock or floating-point guarantee.

In the direction comparison, the first and second charts use relative
exponents three halves and three quarters respectively. Direction
refers to the sign of the increment in the straightened variable.
The worked cost problem starts at height one at time one. Its rate is
one eighth times height raised to the power minus three fifths. The
target is the height at time 1.5 within one part per million.

The original menu pairs ten clocks and ten states with one, two, four
or eight steps. The all-count extension changes the numbering. There,
57 means one squared-state step and 455 means five ordinary steps.
Literal and reduced bills are different ways of counting work and
expression size. A size price multiplies size before adding work.
A frontier keeps undominated choices, including ties.
A strict choice requires every distinct rival to lose on some measure.
No claim of priority is intended.

## Which change is worth trying?

- [Power.constantBody](../../studies/powers/Power.lean#L49) A power clock makes a power integrand constant on positive inputs when its exponent is one more than the original power and is nonzero.
- [Panels.linePanel](../../studies/powers/Panels.lean#L28) For positive endpoints, half of one plus the original power gives a linear integrand and an exact midpoint panel when that clock exponent is nonzero.
- [State.powerState](../../studies/powers/State.lean#L8) A state power removes a power of the unknown and admits decoding on the positive branch when the original exponent differs from one.
- [D07.cutoff](../../studies/powers/D07.lean#L16) For the separate problem starting at height one at time one with rate twice the squared height, a positive continuous solution cannot extend to time 1.5.
- [MovingBalance.reference](../../studies/powers/MovingBalance.lean#L102) A ratio from a qualifying linear system gives the moving balance solution on the interval under the stated sign and existence assumptions.

## Does cancelling the first error term suffice?

- [Coefficient.localCoefficient](../../studies/powers/scalar/Coefficient.lean#L101) Under the stated regularity assumptions the first two derivatives agree at zero step, and one sixth of the third derivative difference (solution minus midpoint) equals the local cubic coefficient.
- [ScalarLaw.zero_iff_affine](../../studies/powers/scalar/ScalarLaw.lean#L39) On a connected open interval with the two differentiability assumptions the cubic term vanishes everywhere exactly when the fifth power of the field is affine.
- [Consequences.quartic_eq](../../studies/powers/scalar/Consequences.lean#L36) Under that affine law and the extra differentiability hypothesis the fourth order expression still depends on the cube of the slope.
- [Primitive.primitive](../../studies/powers/scalar/Primitive.lean#L19) A fifth power affine in the new coordinate with nonzero slope reveals a local primitive of the reciprocal physical field where both rates are nonzero, without pricing inversion.
- [Cubic.choices](../../studies/powers/Cubic.lean#L72) After fixing the clock, the cubic condition selects the nonzero state powers equal to one minus the field exponent or five quarters of that difference.
- [Sign.failedDecode](../../studies/powers/Sign.lean#L150) A positive exact ratio and intermediate factor can still leave a negative numerical update, so check the inverse domain.

## Which of two charts benefits from reversing direction?

- [Mechanism.decoded](../../studies/powers/direction/Mechanism.lean#L55) With a positive start, a positive factored update can be decoded by applying the reciprocal power to its factor when the exponent is nonzero.
- [StepValues.data](../../studies/powers/direction/StepValues.lean#L31) From a positive start, the normalized roots and both updates meet the positivity and cube conditions for a nonzero increment above the branch limit.
- [Direction.backwardB](../../studies/powers/direction/Direction.lean#L35) The second normalized update exceeds the exact ratio for a negative increment strictly between minus one and zero under the cube equations.
- [Ordering.normalized_A_gt_B](../../studies/powers/direction/Ordering.lean#L60) The first normalized update exceeds the second for either nonzero direction above the branch limit, which alone says nothing about closeness.
- [PhysicalStep.preserveB](../../studies/powers/direction/PhysicalStep.lean#L40) The second chart keeps both the midpoint stage and final update positive when the starting value and exact next value are positive.
- [MonotoneStep.forward](../../studies/powers/direction/MonotoneStep.lean#L32) With a fixed positive increment the first update preserves ordering of positive starts under the specified root equations.
- [Decode.closer](../../studies/powers/direction/Decode.lean#L23) For positive values a point strictly between a rival and the target stays closer in relative error after decoding by a nonzero power.
- [Progression.chooseB](../../studies/powers/direction/Progression.lean#L129) For a nonzero decoding exponent, the second recurrence wins in decoded error after any positive number of equal negative increments leaving the exact final value positive.
- [Application.comparison](../../studies/powers/direction/Application.lean#L95) With a positive start, a positive exact final value and a nonzero decoding exponent, the three-halves chart wins on equal positive increments and the three-quarters chart on equal negative ones.

## How is the worked power problem connected to the physical equation?

- [Physical.witness](../../studies/powers/costs/Physical.lean#L43) An explicit positive curve solves the initial value problem on the interval from 1 to 1.5, with the derivative checked in the interior.
- [Transport.transported](../../studies/powers/costs/Transport.lean#L26) The transformed slope includes both time and state factors for positive coordinates and nonzero exponents.
- [Coordinates.state_only](../../studies/powers/costs/Coordinates.lean#L30) With ordinary time, a nonzero state exponent and a positive midpoint stage, the general power step reduces to the state-only endpoint formula.
- [Domain.positive](../../studies/powers/costs/Domain.lean#L27) For the stated nonzero state powers between minus two and four the midpoint and updated coordinates stay positive.
- [LogCharts.bothChain](../../studies/powers/costs/LogCharts.lean#L40) Taking logarithms of both coordinates yields the stated rate along a positive differentiable solution.
- [TimeGrid.equispaced](../../studies/powers/costs/TimeGrid.lean#L17) The half-step nodes are equally spaced in transformed time for a positive count and in-range indices.
- [Accumulation.step](../../studies/powers/costs/Accumulation.lean#L45) Checked integer inequalities propagate a real enclosure through a midpoint step, provided the incoming state and coefficients are already enclosed.

## Which settings actually meet one part per million?

- [Ordinary.pass8](../../studies/powers/costs/Ordinary.lean#L198) Eight ordinary steps meet the tolerance in the stated reference interval, without proving that eight are necessary.
- [ChangedState.classify](../../studies/powers/costs/ChangedState.lean#L137) Of the eight listed one-step state powers with ordinary time, only squaring passes throughout the reference enclosure.
- [TimePowers.fail180](../../studies/powers/costs/TimePowers.lean#L150) A square-root time change with unchanged state misses the target in one step for this equation.
- [LogCases.fail212](../../studies/powers/costs/LogCases.lean#L68) A lower reference bound already rules out the single logarithmic state step with ordinary time.
- [LogStateTime.fail](../../studies/powers/costs/LogStateTime.lean#L220) Nine specified one-step choices with logarithmic state miss the target, including the case with logarithmic time.
- [LogTimeState.fail](../../studies/powers/costs/LogTimeState.lean#L155) The eight listed one-step power states miss the target with logarithmic time.
- [RepeatedLogState.fail](../../studies/powers/costs/RepeatedLogState.lean#L209) The listed repeated logarithmic state runs miss the target at two, four and eight steps.
- [RepeatedLogTime.fail](../../studies/powers/costs/RepeatedLogTime.lean#L291) With ordinary state the logarithmic clock still misses at the three tested longer counts.
- [PowerRows.fail](../../studies/powers/costs/PowerRows.lean#L494) With ordinary state, the sixteen listed combinations of a changed power clock and two or four steps miss the target.
- [FormulaBindings.example](../../studies/powers/costs/FormulaBindings.lean#L6) The first anonymous equality checks that menu position 12 selects the intended log-state formula by definition, without testing its error.

## Why are two answers left on the original menu?

- [B109Menu.winners](../../studies/powers/costs/B109Menu.lean#L53) If the listed accuracy obligations hold, each of two positions forces every other accepted position to sacrifice a resource under each bill.
- [B109.winners](../../studies/powers/costs/B109.lean#L75) For the stated acceptance test the ordinary eight-step and squared-state one-step choices both survive regardless of the unspecified results.
- [Exhaustion.literalFront](../../studies/powers/costs/Exhaustion.lean#L64) Under the rejection and acceptance premises the literal cost frontier consists of just the two identified choices.
- [Both.frontiers](../../studies/powers/costs/Both.lean#L48) Both bills give the same two frontier positions provided the extra candidates miss the tolerance.
- [PhysicalBoth.physicalFrontiers](../../studies/powers/costs/PhysicalBoth.lean#L32) A solution of the physical problem supplies the endpoint comparison provided the extra misses have been shown against that solution.
- [Capstone.frontiers](../../studies/powers/costs/Capstone.lean#L53) Combining the extra error checks with the physical solution leaves exactly the two stated positions under both bills.
- [Price.literalOpt](../../studies/powers/costs/Price.lean#L119) Given the specified pair and a positive size price, the literal bill changes winner at 308 divided by 9 and retains both at equality.
- [Decision.opposite32](../../studies/powers/costs/Decision.lean#L19) At size price 32 the reduced bill picks the ordinary eight-step method while the literal bill picks the squared-state single step.

## What changes if every positive step count is allowed?

- [EveryCount.coverage](../../studies/powers/costs/EveryCount.lean#L77) Every index outside the finite obligation list is dominated on cost by position 57 or 455 under each bill, before assessing accuracy.
- [Reuse.verdict](../../studies/powers/costs/Reuse.lean#L20) Mapping each new index in the reused subset back to the original menu leaves only new position 57 passing.
- [Bindings.partition](../../studies/powers/extended/Bindings.lean#L27) The 72 obligations split without repetition into 58 reused and 14 additional checks, a count rather than an error proof.
- [PlainCounts.pass5](../../studies/powers/costs/PlainCounts.lean#L40) Five ordinary steps already meet the same tolerance, a count absent from the original menu.
- [OddLogState.fail5](../../studies/powers/costs/OddLogState.lean#L132) Five steps with logarithmic state and ordinary time still miss the tolerance.
- [OddLogTime.fail5](../../studies/powers/costs/OddLogTime.lean#L104) Five steps with logarithmic time and ordinary state also miss the tolerance.
- [OddPower.fail](../../studies/powers/costs/OddPower.lean#L254) At three steps the eight listed changed power clocks all miss with ordinary state.
- [EveryPrice.optima](../../studies/powers/costs/EveryPrice.lean#L66) Under the supplied acceptance conditions and at positive size prices, the reduced bill switches at 17 and the literal bill at 176 divided by 9, with ties at each threshold.
- [AllCounts.opposite18](../../studies/powers/costs/AllCounts.lean#L76) Once all positive counts are admitted, price 18 selects five ordinary steps on the reduced bill and one squared-state step on the literal bill.
- [PriceRule.switch](../../studies/powers/extended/PriceRule.lean#L15) When one candidate saves work but uses more space, a single positive price separates the two rankings with equality at the crossing.
- [OnePower.frontiers](../../studies/powers/extended/OnePower.lean#L135) Adding the exact eight-fifths state power leaves it alone on the reduced frontier but alongside both previous choices on the literal frontier.

## Can a price reveal every tradeoff?

- [CapsPrices.strictIffCap](../../studies/powers/clocks/Caps%20and%20prices/CapsPrices.lean#L56) With equal accuracy credit for passers, a strict tradeoff is equivalent to unique optimality at the candidate's own cap.
- [Missed.missed](../../studies/powers/clocks/When%20a%20price%20misses%20a%20winner/Missed.lean#L28) The middle choice trades work for size (see strict just above), yet at every linear price at least one extreme beats it.
- [PriceBridge.uniqueStrong](../../studies/powers/clocks/Price%20bridge/PriceBridge.lean#L74) A unique winner at a positive size price under an error limit forces a strict raw tradeoff.
- [AllCount.bounded](../../studies/powers/clocks/All%20count%20proof/AllCount.lean#L86) With positive integer work per step, nonnegative integer setup work and fixed chart sizes, the stated ordering assumptions let us test strictness against counts up to the candidate's work bill.
- [Pruning.allCaps](../../studies/powers/clocks/All%20count%20proof/Pruning.lean#L87) A certified work cut preserves all least-work identities for every pair of error and size limits.

## What evidence justifies skipping a calculation?

- [Cut.pareto](../../studies/powers/evidence/Proof%20of%20a%20cut/Cut.lean#L38) A safe deletion preserves the full frontier when the supplied safety condition covers each omitted rival.
- [ClockBlock.frontiers](../../studies/powers/evidence/Finite%20proof/ClockBlock.lean#L57) The specified eight-chart block through 128 steps can be removed under the supplied cost and error bounds, with or without the accuracy floor.
- [Preservation.prices32](../../studies/powers/evidence/Preservation/Preservation.lean#L72) On a finite list, keeping every cheapest identity is necessary and sufficient to preserve the complete winner set at size price 32.
- [Anchors.transferFails](../../studies/powers/extended/Anchors.lean#L58) A cut can preserve the source frontier and still lose a target winner despite agreement on the tested visible choices.
- [PriceValue.valueIff](../../studies/powers/evidence/Price/PriceValue.lean#L20) To certify a minimum cost, observe one passer at that price and reject every cheaper option, leaving possible ties unresolved.
- [PriceEvidence.necessary](../../studies/powers/evidence/Proof/PriceEvidence.lean#L43) For each requested bill, certifying all cheapest identities requires observing every candidate priced no higher than every passer, including failures and ties.
- [Adaptive.allThree](../../studies/powers/evidence/Proof/Adaptive.lean#L198) To certify all three winner sets, also observe every candidate, passing or failing, whose compromise score is no greater than that of every passer.
- [Regret.compromise](../../studies/powers/evidence/Regret/Regret.lean#L123) A constructed third choice uniquely minimizes the compromise score despite winning neither bill separately.
- [StrictEvidence.passBitsInsufficient](../../studies/powers/evidence/Strict/StrictEvidence.lean#L167) Identical pass flags and an identical candidate score can hide a tie that destroys strictness.
