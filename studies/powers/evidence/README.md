# How much evidence does a framing choice require?

Different questions about a finite menu need different observations.
One paired solve reveals whether a setting passes for both bills. Under
the unknown-outcomes model, unexplored pass bits may vary independently.

| Question | What to read |
| --- | --- |
| What is the minimum price? | [Price](Price/README.md) requires one witness and all cheaper failures. |
| Do I know every tie? | [Proof](Proof/README.md) includes equal-price alternatives and an adaptive search. |
| Which passer compromises least between two prices? | [Regret](Regret/README.md) assumes both minimum prices have already been certified. |
| Does every alternative sacrifice accuracy, work or size? | [Strict](Strict/README.md) needs information about raw errors beyond pass and fail. |
| What can I safely remove? | [Proof of a cut](Proof%20of%20a%20cut/README.md) shows how flooring the error can create ties. |
| Can one comparison remove eight charts? | [Finite proof](Finite%20proof/README.md) supplies the conditional implication for V001. |
| When does deleting settings preserve a whole list? | [Preservation](Preservation/README.md) characterizes the exact condition for finite menus, including ties. |

## How to check

Use Lean 4.28.0 through elan and Python 3.10 or later. Run
`python -I -S -B check.py` in each of the seven folders. In Proof also
run `python -I -S -B check_adaptive.py`. The eight runners require 47
named axiom reports in total and reject altered statements. Each folder
documents its own acceptance criteria. No hosted account is involved.

## What supplies the inputs?

For V001, the [curvature argument](../curvature/General%20bound/README.md)
and the [price laws](../curvature/Prices/README.md) supply the inequalities
used by the last implication. Their checkers use exact fractions. See also
the [second derivation](../curvature/Normalized%20step/README.md) and the
[one-step bound](../curvature/First%20step/README.md).

The [floating-point comparison](../curvature/Implementation/README.md)
uses the public [grid evaluator](../grid/README.md) for eight charts.
It can also compare an existing historical ledger supplied by its reader.
Lean verifies
the implications from the inequalities. The analytic and numerical work
is separate. A result on these charts gives no automatic exclusion on
other equations. The [36-trip transfer check](../keep/README.md) gives a
concrete counterexample and tests several ways to protect useful settings.
