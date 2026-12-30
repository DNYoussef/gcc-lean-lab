# Mathematical studies

A vote can change a receipt while leaving the outcome fixed. Repeating a
report can raise an aggregate score while supplying no new observation.
A change of variables can flatten an equation while worsening the answer
after rounding. Each study identifies what a change preserves, gives a
test for it, or constructs a case where it fails.

## Choose a question

| Question | Start here |
| --- | --- |
| Can people change outcomes, leave or recover from mistakes? | [Agency and the cost of exit](agency/README.md) |
| What can cooperating agents guarantee under uncertain observations? | [Carse's games and the alignment models](cooperation/README.md) |
| What can we prove from a particular reading of Carse or Fuller? | [Voice, shared history and tetrahedron contacts](passages/README.md) |
| When do equations from different subjects describe the same operation? | [Connections between models](connected/README.md) |
| Is an extra observation worth paying for? | [Decisions under incomplete information](decision/README.md) |
| How much must two cost tables disagree to be told apart? | [Diagonal measurements](diagonal/README.md) |
| When is midpoint integration exact? | [Changes of state](affine/README.md) |
| Can a change of coordinates flatten every slope? | [Limits of flattening](flatten/README.md) |
| When can we discard an option without losing a tradeoff or a tie? | [Comparisons and certificates](tradeoffs/README.md) |
| How do time and state powers affect accuracy, operation count and size? | [Power charts](powers/README.md) |
| How do local limits constrain a radial profile? | [Four conditional shell calculations](warp/README.md) |

For the earlier research collection, use the [22 studies by
question](../research/study-index.md).

## A small example of a failed shortcut

On a [synthetic test](powers/keep/README.md), each of 18 equations
contributed two trips. Removing the same eight charts everywhere lost
a tradeoff on 20 of the 36 trips. Keeping every state choice in the row
nearest the matching time power allowed 18,432 of 460,800 settings to
be omitted without losing any recorded tradeoff or cheapest passing tie.

All settings were measured to check this. The counts describe that
finite grid. The study does not establish time saved, uniqueness, or the
best rule on a new equation. The [preservation proof](powers/evidence/Preservation/Preservation.lean)
explains why keeping a price can still lose one of its tied winners.

## Reproduce the proof checks

Use the repository's pinned Lean 4.28.0 and Mathlib, and Python 3.10
or later. Run these commands from the repository root after setting up
the dependencies as in the [lab guide](../README.md).

    lake build LabAudit GrossmanKatz Synergetics CrossMath Connections FullerResearch ObserverResearch WallResearch
    lake env python -I -S -B studies/check.py

The second command is a separate release check. It checks a SHA-256
digest of the 269 relative source paths and their file contents. Preserve
the original line endings. The digest catches a truncated or missing
source, even if all the remaining proofs compile. It does not authenticate
the checker itself. Use a trusted checkout.

The checker rejects a planted axiom and a theorem that relies on it
through an import. These tests use a temporary directory. It compiles the
study sources with warnings treated as errors and checks declarations
using the lab's axiom collector.
It allows propositional extensionality, classical choice and quotient
soundness. Some studies use short module names also used elsewhere. The
[runner](check.py) copies source bytes into an isolated directory,
gives four leaf modules distinct build names, and checks the independent
examples with conflicting declarations in separate groups. To retain
the objects, append `--output` followed by a new directory outside this
repository. Expect `All companion modules passed.`

By default the checker runs one Lean process per CPU, up to four at once.
Use `--jobs` to choose another number, such as `--jobs 1` on a machine short
of memory. With any number it continues past a failure and lists every
module as PASS, FAIL (Lean rejected it), BLOCKED (an import did not pass) or
ERROR (a timeout or another problem running Lean). `--timeout` sets the
limit in seconds for each Lean process, 1800 by default. `--total` sets a
limit for the whole check, after which the remaining modules are listed as
UNREACHED. The exit code is 0
if everything passed, 3 if Lean rejected a module and nothing else went
wrong, and another nonzero code otherwise.

When importing retained objects, use these names to distinguish the four
studies from modules with the same filenames in the lab.

| Source in this collection | Name for import |
| --- | --- |
| [Calibration](decision/Calibration.lean) | `StudyCalibration` |
| [Decision](powers/costs/Decision.lean) | `StudyDecision` |
| [Resolution](tradeoffs/Proof/Resolution.lean) | `StudyResolution` |
| [Certificate](tradeoffs/Example%20proof/Certificate.lean) | `StudyCertificate` |

The numerical experiments use their own reproduction instructions.
Some compare against exact bounds, others against stored results.
Read the [public edition note](powers/Public%20edition.md) before using
a plan checksum. This public comparison is retrospective. It does not
establish performance on a future blind trial.
