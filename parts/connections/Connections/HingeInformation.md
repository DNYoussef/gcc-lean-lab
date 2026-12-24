# How much do you need to see before turning a hinge?

**For a 30-degree turn, nothing. For a 90-degree turn, one bit.**
Here the only forbidden event is landing on or passing through a
specified corner. The same two starting positions and the same two
commands give different information requirements as the turn gets longer.

## Try it with two triangles

Hold the first triangle at A (0,0,0), B (2,0,0) and C (1,1,0).
A second triangle shares AB. Its loose corner starts at (1,0,1)
or (1,0,-1). All three squared distances from it to A, B and C
are two in either placement. Repeating those exact readings cannot
identify the side. The hinge bars fix just the distances to A and B.
The distance to C is an initial reading and can change during the turn.

Choose a direction around the oriented edge from A to B **before**
moving. Use the same two rotation commands regardless of where the
corner started. In `sameSense` both starts use the same rotation about
the positive x-axis for a given command. Theorem `unitTurn` checks the
cosine and signed sine lie on the unit circle over the stated range.
A command such as "turn toward the flat square" would leave the choice
of direction to someone who already knows the side. From above, the positive turn initially moves toward
negative y. From below, that same turn initially moves toward positive y.
For a quarter turn the endpoints are as follows.

| Starting side | Positive turn | Negative turn |
| --- | --- | --- |
| Above | Flat square | Hits C |
| Below | Hits C | Flat square |

In `swing`, `up = true` means above and `cmd = true` means the positive
turn. Theorem `finish` gives the four entries. The rule in `information`
uses the positive turn when the report matches the one from above.

At any shorter positive angle neither command reaches C. For example,
after 30 degrees the moving corner has second coordinate plus or minus
one half. It would need to reach one to hit C. So a fixed positive
turn works from either side if the task allows that shorter move.

At 90 degrees no common command works. The single question "Is the
height positive?" separates the two starts. Turn positive for yes,
negative for no. This is minimal among deterministic reports for
these two possible starts. A report with only one possible value
leaves them together. If the task requires reaching the flat square,
the shorter turn does not accomplish it.

## What connects the proofs?

[HingePath](HingePath.md) asks whether a continuous path exists between
a specified start and a specified end. [The shared report test](JointExit.lean#L16-L35) asks whether
one permitted action works throughout a group linked by shared reports.
[The decision examples](Decisions.md#can-both-people-recommend-the-same-exit) explain why
sometimes a decision is possible without identifying the world.

[HingeInformation.lean](HingeInformation.lean) uses both modules.
The parameter in `swing` is the sine of the angle, from zero to one.
The height keeps its starting sign times the square root of one minus
the parameter squared. The second coordinate is the parameter with
the sign set by the direction and starting side. The formulas specify
how the two starts respond to a command. The controller sees only its
report. Separate theorems `begins`, `continuousTurn` and `fitsTurn`
check the start, continuity and bar lengths for both commands from
both starts. Theorem `clearance` says when the corner avoids C.
`Permitted` requires only a positive stop, both bars and clearance. Theorem `information` uses `JointExit.necessary` to exclude
a shared report at a quarter turn and constructs a rule for all
remaining cases. See `blindQuarter`, `oneBit` and `short` for the tests.

This is a mathematical example of the distinction between a joint
and a choice under limited information. The hinge interpretation of
Fuller is described in HingePath. The question of which report lets a
preselected turn avoid C is ours. We do not attribute this model to
Fuller. It assumes exact readings, no feedback and no option to
abstain. It checks no physical clearance margin, thickness or hardware.

## Replay

Place HingeInformation.lean and this note in parts/connections/Connections
beside HingePath.lean, HingePath.md, JointExit.lean and Decisions.md.
Links assume this installed location in the lab repository.
From the lab root with Lean
4.28.0 and the Mathlib revision pinned by lake-manifest.json, build
the imports first. Then check the example.

    lake build Connections.HingePath Connections.JointExit
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/HingeInformation.lean

In a scratch copy change only `Permitted (1/2)` to `Permitted 1`
in the statement of `short`. The final `norm_num` should fail because
one is not less than one. Theorem `blindConstant` proves that the
altered statement is false.
