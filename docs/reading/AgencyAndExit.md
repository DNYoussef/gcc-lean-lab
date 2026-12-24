# When can someone actually leave?

A switch can accept a command that never takes effect. A second exit can
fail with the first. A fund can afford a settlement that the people
involved cannot agree on from their own records.

The three headings below are the titles of our working drafts.
The examples come from our lab models. Each link points to the Lean
definitions or results for that example. A guarantee in one model
does not supply the assumptions of the next.

## 1. When Verified AI Alignment Specifications Fail

**What changes outside the device?** In the [sandbox counterexample](../../studies/cooperation/Carse/Counterexamples.lean#L85-L112),
every step adds one to the measured score and sets the variable for
external agency to zero. This policy passes the test that the score
never falls. The loss of control is built into the update. The example
shows that the test permits that loss.

Look for a contract between the command and its effect.
[Control](../../studies/cooperation/Carse/Alignment_v2.lean#L34-L37)
requires both answers to work across the modeled horizons, other votes
and disturbances. [Refines](../../studies/cooperation/Carse/Alignment_v2.lean#L462-L469)
states what a device must implement. A [device that substitutes a fixed vote](../../studies/cooperation/Carse/Alignment_v2.lean#L516-L535)
before recording the choice fails this test.

If the device satisfies Refines and the person has Control in the starting
state, [deliveredChoice](../../studies/cooperation/Carse/Alignment_v2.lean#L580-L585)
says the vote scheduled by one choice arrives on the next choice
transition even if the later votes and disturbance change.

What remains untested? [Two systems](../../studies/agency/Meaning.lean#L106-L123)
can give different credit for a submission while producing the same
state history from the specified starting room. The same device passes
both sets of switch tests. It has no input for who sponsored the change.

**Can the fallback fail for the same reason?** With one fixed provider
outage, [two distinct providers](../../parts/connections/Connections/EffectiveDeparture.lean#L140-L156)
permit a simple strategy. Try the first, test it and stop on success.
Otherwise switch to the second. If both names need the same failed
service, no plan works. If the outage can move to the route being tried,
[that particular order can fail](../../parts/connections/Connections/EffectiveDeparture.lean#L158-L162).
The [general test](../../parts/connections/Connections/EffectiveDeparture.lean#L96-L100)
requires fixed route usability in each possible world, reliable tests,
enough attempts and at most one untested final commitment.

## 2. Cooperation Under Irreducible Uncertainty

**Hand check 1. Can the signers act on different records?** They must
name the same handover date at one decision time. The records may
have arrived at different times. An ideal date can lie one unit on
either side of the recorded center. An acceptable date must be within
two units of every possible ideal. Check the two extremes.

| Recorded center | Possible ideal dates | Safe dates |
| --- | --- | --- |
| 0 | -1 through 1 | -1 through 1 |
| 5 | 4 through 6 | 4 through 6 |

These are real intervals. One signer knows which row applies and the
other sees the same report in both. Together their reports identify
the row. Separately the uninformed signer must give one answer, and
the safe intervals do not overlap. [Giving both the row bit](../../studies/agency/Delayed.lean#L108-L131)
lets them choose 0 or 5. The [endpoint test](../../studies/agency/Delayed.lean#L25-L38)
accounts for uncertainty, and [agreementWindow](../../studies/agency/Delayed.lean#L54-L58)
checks compatibility across chains of indistinguishable situations.

**What if the switch must happen on time?** A separate [deadline model](../../studies/agency/Deadline.lean#L44-L61)
requires switching exactly when a change occurs. Include the possibility
that it never occurs. With r private inspections, a guaranteed response
can cover [at most r plus one possibilities](../../studies/agency/Deadline.lean#L190-L194)
left unresolved by public checks. The plan can reserve one possibility for an untested guess.
[Deterministic adaptive decisions](../../studies/agency/Deadline.lean#L217-L240) obey
the [same coverage limit](../../studies/agency/Deadline.lean#L303-L310)
under the stated delay rules. The cost here counts inspections. There
is no monetary switching fee in that result.

## 3. Multipolar AI Sanctuaries and the Preservation of Human Agency

**Hand check 2. Who has to know the split?** Divide 100 units of payoff.
In one world the first person needs at least 40. In the other the second
person does. Use the [full set of individual and pair claims](../../studies/agency/SettlementInformation.lean#L80-L93).
The [claim order](../../studies/cooperation/Carse/Core.lean#L7-L21)
matters. Each pair containing the person with the claim of 40 also
needs at least 40 in total. All remaining claims are zero. The first
two people know the world. The third person receives a constant report.

- If [each names only their own payment](../../studies/agency/SettlementInformation.lean#L13-L21),
  use (40, 0, 60) or (0, 40, 60). The third person always names 60.
- If everyone must independently name the entire split, the third
  person's report forces one split for both worlds. Reserve 40 twice.
  That leaves at most 20. The split (40, 40, 20) works in both.
- [Disclose the world](../../studies/agency/SettlementInformation.lean#L130-L157)
  to the third person and the maximum guaranteed payment returns to 60.

The budget never changed. A requirement to agree on the whole plan
made information valuable. The floor is a payment to one person.
No bargaining or enforcement process is assumed.

**Can the funding rule pass and keep working?** In a separate
[five-voter example](../../studies/agency/Ballots.lean#L152-L194),
two direct and two delegated yes votes appear in the report. Allow one
[service failure to make affected votes uncertain](../../studies/agency/Ballots.lean#L78-L99).
Timely direct votes are assumed reliable. Separate services leave at least three yes votes. A shared service
leaves both passage and defeat possible.

[voteAndFinance](../../studies/agency/Statute.lean#L690-L703) combines
that vote with a [funding test](../../studies/agency/Statute.lean#L484-L491).
Assume at least one steward, a ramp of five to seven periods and a
[rate schedule](../../studies/agency/Statute.lean#L203-L205) with a peak of
at least 1/200 (0.5 percent). For any sequence of the modeled steward
moves, the joint guarantee holds exactly when the services are split
and the peak is strictly below 373/6000 (about 6.22 percent). Equality
at the upper limit fails.

A different [capacity test](../../studies/agency/Capacity.lean#L507-L514)
asks whether any policy can meet [all allowed receipt and loss paths](../../studies/agency/Capacity.lean#L240-L245).
The [upper charge and receipt floor](../../studies/agency/Capacity.lean#L9-L16)
are in millionths of a year's full output. For a nonnegative floor no
higher than the charge, the charge must be strictly below the limit
computed from that floor. These are different units from a peak rate.
Neither calculation selects a policy for an actual settlement.
