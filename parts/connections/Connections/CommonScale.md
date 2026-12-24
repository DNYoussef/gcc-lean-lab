# Can one scale explain both choices?

Take the worst of three losses. Each loss may have its own strictly
increasing scale. Use the same three scales for both questions.
Could the recommended setting in each question at least tie its rival?

For these four rows the answer is no. This rules out positive weighted
maxima and also nonlinear stretches of each axis. The issue is the
ordering across questions, even before any tie breaking.

| Row | Question and key | Relative error | Work | Nodes |
| --- | --- | ---: | ---: | ---: |
| A | D002, 23 | 8.816038475215889e-10 | 10243 | 58 |
| B | D002, 9 | 1.5101577066709413e-09 | 7170 | 47 |
| C | R008, 2 | 3.153977207023126e-07 | 27 | 23 |
| D | R008, 58 | 1.4172009044478669e-13 | 30 | 24 |

## Check it by hand

1. Suppose A ties or beats B. Both resource losses of B are strictly
   below the corresponding losses of A. Only B's error can be large
   enough to reach A's maximum. This is [cover](CommonScale.lean#L18).
2. C has greater error than B. C's error loss therefore covers both
   resource losses of A, even if those scales have unusual shapes.
3. D costs strictly less than A on both resources. Its error is also
   strictly below C's. All three losses of D are strictly below C's
   error loss. D beats C outright.

[obstruction](CommonScale.lean#L32) permits even equal scored errors
at B and C. The three input orders may differ, but their transformed
values must share a linear order so that [score](CommonScale.lean#L14)
can take a maximum. [fourRows](CommonScale.lean#L89) checks the integer
instance for arbitrary strictly increasing scales into such an order.

## When the comparison goes the other way

[possibleIff](CommonScale.lean#L51) treats two isolated comparisons on
natural-number levels with natural-number-valued scales. The
impossibility direction holds for any linear score order by
[obstruction](CommonScale.lean#L32). A has less error than B but costs more in both
resources. C has greater error than D but costs less in both resources.
D is cheaper than A in both resources. Under these hypotheses A and C
can both tie or beat their respective rivals exactly when C's error is
strictly below B's.

For the possibility direction, assume C's error is strictly below B's.
Shift both cost columns up by C's error level plus one. Leave errors below B's unchanged. At B's error and above, add a
jump equal to A's two original costs plus C's error level plus two.
Each scale is strictly increasing. B's error now exceeds all of A's
losses. C and D are compared by costs alone, which favor C. This builds
a scale for the two comparisons. Other rows could still win in larger
menus. The criterion does not require linear weights and does not
assert that linear weights suffice.

## Source and scope

The four rows come from two unpublished data tables of the author's,
one per question. The question labels identify the tables, and the keys
identify rows within them. They do not point to a public file. The numbers used here are all reproduced:
the decimals in the table above and the integers in the Lean file at
the lines linked below. A reader can check the comparisons from those
alone, but not the measurements behind them.

A separate Python check, also unpublished, applied the author's
ranking rule to the full list of settings for each question.
It selected A and C, with B and D on their respective frontiers.
That rule rescales each menu separately,
so the contradiction does not apply to it. A rule that removes either
rival before scoring would also need a separate analysis.

All four rows passed the one-part-per-million limit and exceed the
1e-13 scoring floor. The integer inputs
[a23 and b9 and c2 and d58](CommonScale.lean#L83-L86)
multiply the displayed decimal errors by ten to the power 29 exactly.
This conversion preserves the error comparisons. No numerical solver,
forecast or floating-point implementation is proved correct by Lean.
If rounding merges levels, check the strict hypotheses again.

## Replay

Place the two files together in parts/connections/Connections of the
lab repository. From its root with Lean 4.28.0 and the Mathlib revision
pinned by lake-manifest.json (8f9d9cff6bd728b17a24e163c9402775d9e6a365), run

    lake build Mathlib.Order.Monotone.Basic
    lake env lean -j1 -DwarningAsError=true parts/connections/Connections/CommonScale.lean

For a negative control in a scratch copy, replace the final size 24
in d58 by 58. The strict comparison with A then fails in fourRows.
