# Which settings must a sound chooser inspect?

Suppose you returned setting A. Keep every known work and size price fixed.
Change just the failure status or error of one setting in a copy of the
results, then rerank the **whole** menu under the original rule. If A is no
longer a winner, a chooser guaranteed correct on every possible table had to
read the changed setting on the actual run. Each distinct setting for which
this test succeeds adds one required call for a chooser returning A here.
A chooser returning a different valid winner has its own test. Ten alternative errors for the
same setting still force only one call. [countWitnesses](ChoiceQueries.lean#L41-L93)

Decide what answer you owe before counting.

| Promised answer | Which change invalidates it? |
| --- | --- |
| One acceptable winner | The returned setting drops out. A new tie alongside it leaves the answer valid. |
| Every winning identity | Some setting enters or leaves, including one that tied. |
| Abstention when nothing qualifies | At least one setting becomes a winner. |

[exactMembership](ChoiceQueries.lean#L95-L128)

## Why adaptivity does not remove the need

A deterministic decision tree can stop after any reply or use that reply to decide what to
ask next. Its transcript records every key and value in order, including repeat
visits. A repeated key always returns the same reply. If a second table agrees on every key read in the first run, induction
down that actual branch gives the same next question each time and ultimately
the same output. A sound chooser cannot give this common answer if the answer
is invalid on the second table. [Tree and replay theorem](ChoiceQueries.lean#L8-L39)

The assumption is that unmeasured errors and failures may vary independently.
The ranking may depend on the whole table, including a changed frontier or
normalization range. For constrained solver outputs, a counterexample table
must itself be possible. The count measures queries on this input. It gives
no price for a query and prescribes no search order.

## A tie you can stop at

Take exactly two settings with identical work and formula size. The only
accepted error level is zero. Both settings actually pass. Ask A first.
If it passes, return A; it wins even if B also passes. Otherwise ask B and
return it on a pass, or abstain on a failure or cap miss. This adaptive
procedure is correct on every table and uses **one call** on the tie.

To announce both names, a chooser must read both settings. Changing either
to a failure removes its name. If both actually fail, changing either to a
pass invalidates abstention. In each example, applying mustRead to the two
witnesses separately forces both distinct keys. The counting theorems record
a lower bound of two calls. On two failures the attaining run follows directly by inspecting Tie.choose:
it reads A, then B, and returns no winner. [Tie strategy and lower bounds](ChoiceQueries.lean#L133-L201)
The exact-set strategy reads both and returns every passing key.
[Two-call upper bound](ChoiceQueries.lean#L287-L297)

## Why counting single changes can miss work

A is already known to pass. B and C actually fail. Their fixed work levels
and sizes, in A/B/C order, are (0,3), (1,2), (2,1). A rival that passes has
the same floored error as A. If just B passes, A wins the two-row comparison.
If just C passes, A also wins. If **both** pass, all three are on the frontier.
Their worst normalized losses are 1, 1/2 and 1, so B takes the decision.
Even to return just one winner, zero additional calls cannot certify A.
One failed rival does settle it on this particular input. The [three-setting calculation](TwoSettings.lean#L134-L164) gives the score
comparisons. The Lean example computes A's status from those comparisons.
Its specification stipulates the other two outcomes from Three.switch:
B wins exactly when both rivals pass, and C never wins.
[No single-setting witness and a required call](ChoiceQueries.lean#L209-L265)
The checked strategy reads B first. If B fails, it returns A immediately.
If B passes, it reads C. [One-call upper bound on two failures](ChoiceQueries.lean#L267-L281)

[Ordered search](OrderedSearch.md) proves an attained query bound for a
different output, the full passing frontier. Here a single changed setting
can certify that a call was necessary; surviving all such changes alone is
insufficient to authorize stopping. This is the standard adversary argument for
deterministic decision trees. The example illustrates the usual gap between
single-change sensitivity and certificate size for a specified answer.
The classical Boolean definitions appear in the survey. [Buhrman and de Wolf, 2002, sections 4.1 and 4.2](https://www.sciencedirect.com/science/article/pii/S030439750100144X)
No priority is claimed.

## Reproduce the Lean check

Use a checkout of the public repository `dnyoussef/gcc-lean-lab` that contains
this page and ChoiceQueries.lean in `parts/connections/Connections/`, beside
TwoSettings.lean and OrderedSearch.md. The links assume that layout.
The repository pins Lean 4.28.0, and its lake-manifest.json pins Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

Check the LF-normalized SHA256 digests of the proof sources.

    TwoSettings.lean  2e943a303f3043559d406df2e96cf8ae2a595dadf2c20f76f24af1a644d8b900
    ChoiceQueries.lean  a930be75a60ac68064efabe7ba1fa163470c0d13ba9bad7c598d8d019bc2560a

From the repository root, use Lean 4.28.0 and its installed dependencies. Build the module and recheck its source with warnings as errors.

~~~text
lake build Connections.ChoiceQueries
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/ChoiceQueries.lean
~~~

As a smoke test, change the second branch of Tie.choose in a temporary copy
to return B without inspecting it. Its existing proof of soundness breaks.
There is also a direct counterexample: when both settings fail, that chooser
returns B. By winnerIff, B wins only on a zero result, and B failed.
