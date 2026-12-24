# Which change of state should I use?

Two powers can give the same leading error estimate and different final errors. For this pair, one observation resolves the tie. See whether the original state raised to the linearizing power rises or falls along the trip.

- If that quantity rises, choose three halves of the linearizing power.
- If it falls, choose three quarters of the linearizing power.

The comparison holds for any common positive number of equal steps in the chosen time coordinate. It compares two specific explicit midpoint calculations over the real numbers. It gives no ranking against a third chart, a cheaper method, or a different step count.

## Prepare the problem

Start with a positive state and a positive independent variable. Suppose the slope is a constant times a power of the independent variable times a power of the state. Subtract the state exponent from one. This is the linearizing power. It must be nonzero.

For the time coordinate use the independent variable raised to its exponent plus one. If that sum is zero, take the natural logarithm instead. In this time coordinate, the original state raised to the linearizing power changes at a constant rate. Multiply the original constant by the linearizing power and divide by the time exponent plus one. In log time omit the division.

The multiplier for direction is the rate times the signed step in the new time coordinate. Calendar direction alone can give the wrong answer. Check that the exact final value of the linear quantity is positive. A zero step, zero rate or zero steps would give a tie.

## What connects the equation to the proof

**Derived by hand.** Call the linearizing power r and the state raised to it W. On positive time and state, the chain rule gives a change of r times the signed integral of the time factor, divided by the number of steps, per equal step in the chosen coordinate. We assume the solver carries its changed state between steps without re-encoding and uses the same signed step in both calculations.

**Proved in Lean.** For these two ratios, with nonzero r, positive initial and exact final W, a nonzero increment and at least one step, Application.carry supplies positive stages. Application.comparison ranks the decoded absolute relative errors in real arithmetic. The proof starts from the recurrence. It does not establish that the physical solution or the floating-point program follows it.

**Sign convention.** Taking the returned value divided by the exact value, minus one, gives one convention for signed error. [Cubic.lean](../Cubic.lean) uses the opposite subtraction in physical3 and exceptional. The cubic coefficients and the fourth-order terms at the second root therefore have opposite signs across the two accounts. Absolute errors agree.

## Follow the proof

1. [Mechanism](Mechanism.lean) proves pointwise change-of-variable identities. The comparison does not invoke them to prove the full differential equation link.
2. [Ordering](Ordering.lean) compares the two updates. [Direction](Direction.lean) compares the relevant update to the exact endpoint.
3. [Monotonicity](MonotoneStep.lean) and [step values](StepValues.lean) let the comparison persist across a sequence of steps. [Decoding](Decode.lean) transfers the order to absolute relative errors in physical units.
4. [Progression](Progression.lean) proves the result by induction in the linearizing coordinate. Even with a negative power, the nearer point stays between the exact and the farther point after decoding.
5. [Positive stages](PhysicalStep.lean) and [the final comparison](Application.lean) justify retaining each solver's own changed state from one step to the next. The implementation needs to undo that change only once at the end. Look for Application.carry and Application.comparison.

## Two limits worth testing

When both answers meet the accuracy target, greater precision might cost an unnecessary coordinate change. A rule for which answer is closer cannot decide which one is worth buying. At sufficiently small steps, machine rounding can also reverse the exact ranking. In a recorded binary64 example, one such reversal occurs at a backward step of one part in 8,192.

## Recheck the mathematics

Use Lean 4.28.0 with Mathlib at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and the matching packages already built. Check the revision separately with `git -C .lake/packages/mathlib rev-parse HEAD` from the lab root. The Lean command assumes the libraries have already been built at that revision. Copy these nine Lean sources into one clean build directory. Include that directory and the packages' compiled library directories in LEAN_PATH. Compile each with the command below, replacing NAME with each stem in order.

```text
lean +leanprover/lean4:v4.28.0 -j1 -DwarningAsError=true -o NAME.olean NAME.lean
```

Use Ordering, Direction, MonotoneStep, Decode, StepValues, Progression, Mechanism, PhysicalStep and Application. The last module prints the axioms for both headline proofs. The controls prove the rising and falling winners, rule out both reversed inequalities and prove the zero-step tie in decoded relative error.
