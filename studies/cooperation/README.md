# What does a report let us decide?

Imagine two situations that give a decision maker the same report.
If each requires a different, incompatible response, no rule using only
the report can succeed in both. If one response works in both, the
decision maker can act without learning which situation occurred.

[Communication.lean](Carse/Communication.lean) makes this precise in
`commonAction`. A rule works for all possible situations exactly when
each report has an action allowed in every situation that could produce
it. The theorem establishes existence. It gives no algorithm or cost
bound for finding the action.

## Two other starting points

- [Reading.lean](Carse/Reading.lean) models questions prompted by James
  P. Carse's *Finite and Infinite Games* (1986). In `verdictUnique`,
  unanimity on a nonempty roster fixes one ballot value. A ballot can
  name several winners.
- [Coalitions.lean](Carse/Coalitions.lean) compares payoffs in a single
  contest with equal division. The calculation assumes a coalition and
  leaves open whether anyone would form it.

[Carse.lean](Carse.lean) imports the full collection. The modules use
Lean 4.28.0 and Mathlib 4.28.0. Each proof concerns its stated model.
The assumptions require separate justification in any real application.
See [NOTICE](NOTICE) for source and adaptation details.
