# Does a surprising measurement help two people agree?

Two loading bays each hold zero or one crate. Each operator knows
the count at their own bay. Both see the same lamp and must each
announce the exact total without consulting the other. A shared
platform can also vibrate or stay still. For this example allow
both conditions at every pair of loads.

**Two lamp readings suffice for the total. Three are necessary and
sufficient if the lamp must also distinguish at least one pair of
conditions invisible even to the pooled crate counts.**

## Try three lamps

1. Light an alarm when both bays are loaded and the platform vibrates.
   Even knowing both loads will not predict the alarm when both are
   loaded. Yet an operator at an empty bay sees a dark lamp whether
   the other bay is empty or full. The alarm is insufficient.
2. Indicate whether the loads differ. If they do, say one. Otherwise
   double your own count. Both operators get the total, although the
   pooled counts predict the lamp perfectly.
3. For different loads show amber. For equal loads show green if
   still and blue if vibrating. Say one on amber, and double your own
   count on either other color. This retains a distinction beyond the
   pooled reports. The lamp alone still cannot tell zero from two.

| Loads | Still | Vibrating | Required announcement |
| --- | --- | --- | ---: |
| Empty, empty | Green | Blue | 0 |
| Empty, full | Amber | Amber | 1 |
| Full, empty | Amber | Amber | 1 |
| Full, full | Green | Blue | 2 |

## Why no two-color design can do both

Find a pair of loads at which the lamp changes with vibration.
Fix the first bay at its value in that pair. Two colors have now
been used for the same total. Change only the second bay's load.
The total changes. Neither earlier color can be reused, since the
first operator would get the same local count and color as before
but need to report a different total. This argument uses only one
operator's obligation. The third lamp shows both can meet theirs.

[capacity](JointInformation.lean#L21) proves a more general bound.
Suppose for each fixed first report every different second report
requires a different answer. Pick the first report where the extra
variation occurs. At one fixed condition choose one lamp reading
per second report. All are distinct. The other condition at the
witness pair adds a reading distinct from every one of them.
For n possible second reports, that requires at least n+1 readings.
The theorem constructs an injection. The counting interpretation
is for finite n. A matching upper bound is proved here only for
the two-bay example.

[Extra](JointInformation.lean#L9) means variation with both local
reports fixed. [Enough](JointInformation.lean#L14) requires a pair
of local rules correct on every triple. Lean checks the
[binary obstruction](JointInformation.lean#L55), the
[alarm and alarmLimit](JointInformation.lean#L69-L71), the [three-color rule](JointInformation.lean#L82),
[its dependence on local counts](JointInformation.lean#L89) and
[the two-color rule](JointInformation.lean#L99).

## Which question about synergy does this answer?

R. Buckminster Fuller's *Synergetics*, sections 101.01-102.00,
and *Synergetics 2*, section 000.129, motivate a question about
predicting system behavior from parts. A total can defeat each
observer separately even though the pooled reports determine it.
Here the stronger test asks whether even the pool misses a difference
in a specified reading. The reading and the required decision are
different targets. Extra variation might just be noise. In this
example vibration is assumed observable by the instrument. No
physical mechanism, intrinsic emergence or information-theoretic
definition of synergy follows from the model.

A concrete example of equal records appears in
[Fuller.Synergy.indistinguishable](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/fuller/Synergy.lean#L45-L55).
The related [instrument criterion](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/fuller/Information.lean#L175-L181)
asks whether an instrument recovers a required distinction for a
particular crystal prediction. Here the display may vary even when
both local reports are fixed. The extra reading
bound concerns exact agreement under that added requirement. It does
not measure the value of vibration data for a different decision.

## Replay

From the gcc-lean-lab repository root with leanprover/lean4:v4.28.0
and Std, run

    lean -j1 -DwarningAsError=true parts/connections/Connections/JointInformation.lean

As a negative control in a scratch copy, change the mixed-load color
in lamp from 1 to 0. The decision check in tight fails.
