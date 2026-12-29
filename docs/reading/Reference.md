# Find a result by question

Pick a question to open one of six guides. Inside each guide, line links
point into the Lean source. An assumption may appear earlier in the file
or in a definition from an imported module. Read those definitions before
carrying a result into a different setting.

## People and decisions

| Guide | Files | Question |
| --- | ---: | --- |
| [Cooperation](CooperationReference.md) | 24 | When can people with different records agree on an action? |
| [Agency](AgencyReference.md) | 52 | Can someone refuse, leave or keep a seat when a service fails? |
| [Passages](PassageReference.md) | 26 | Which ideas about participation or geometric contact can a precise model test? |

## Calculations and comparisons

| Guide | Files | Question |
| --- | ---: | --- |
| [Connections](ConnectionReference.md) | 60 | When do two descriptions preserve the same information, distance or calculation? |
| [Powers](PowerReference.md) | 70 | How does a change of variables affect accuracy and cost in a modeled power equation? |
| [Bounds](BoundsReference.md) | 34 | How far does a guarantee extend under a given model, budget or error measure? |

## Can we promise a minimum without fixing the payment?

Take the [Cooperation example](../../studies/cooperation/Carse/RatchetAndCore.lean#L101)
in cents. Three people divide 100 cents. Each needs at least 10.
A and B together need 70, and each pair involving C needs 60.

Giving A and B 40 each and C 20 meets every claim. It also meets a
[minimum of 15 for C](../../studies/cooperation/Carse/Core.lean#L20).
But giving C exactly 15 would force A and B to receive at least 45
each. That would take 105 cents. The [general minimum test](../../studies/cooperation/Carse/Core.lean#L31-L32)
asks whether a split can pay C at least the promised amount.

## What the count means

The guides cover 266 of the 268 Lean files under `studies`. They do not
yet describe FourPointStatement or MarkedLine. Some files
define models, check examples or collect imports. One result can draw
on several files. The [proof replay instructions](../../studies/README.md#reproduce-the-proof-checks)
explain how to check the collection. A proof leaves open how well the
model describes people or physical systems.
