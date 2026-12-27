# Review record for the reading guides

Commit 3dfda23, dated December 24, 2026, changed 37 files: it added the
pages under `docs/reading`, the examples under `docs/examples`, the guide
to theorems and the companion reading guide, and edited two READMEs to
link to them. Start at `docs/reading/README.md`. This record says how the
release was reviewed, where the reviewers disagreed, and what is still
open.

The review decisions and the local check results below are reported from
retained release records. The review packets, the reviewers' answers, the
audit and the local run logs are not in this repository, so a reader
cannot confirm them from it.

## How the pages were reviewed

The release was covered by 17 paired reviews of written packets. The
packets overlap and include supporting sources. Each packet was read by
two reviewers working separately from the same snapshot, with no tools
and no view of each other's answer. Reviewer requested claude-opus-5-6
high and reviewer requested claude-fable-5-2 high. Actual served
identities unverified.

- The first reviewer approved all 17 packets.
- The second reviewer approved 13 packets and asked for changes on 4.

The four packets covered the seven-contacts example and its replay page,
the Fuller reading with that example, the passage reference, and the
reading landing page with the study guide.

## Why the four packets were published anyway

For this release only, the first reviewer's approval was required. The
owner allowed the second reviewer's request for changes when the findings
showed no false or unsupported statement in a published file, with
explicit exceptions for verification gaps disclosed as follow-ups. The
release record says that an independent audit checked every finding and
ruled all four packets eligible. Auditor requested gpt-6.2-sol high.
Actual served identity unverified.

The audit ruled an earlier packet ineligible over an imprecise citation.
The correction names chapter 11, "Jitterbug", locates the passage
"Topology and Phase" at PDF pages 208-209, and removes the unverified
print page numbers. Three affected packets were reviewed again.

The rule does not carry over. Later changes to these pages need two
approvals or a new decision.

## What the second reviewer asked for and did not get

All of these are open.

1. The replay on the seven-contacts page checks Lean's exit status and
   the axiom report for `sharpLinked`. A weaker statement with the same
   name and axioms can pass. Compare the file's SHA-256 with the file at
   3dfda23, or compare the theorem statement at lines 47-53 of
   `SevenContacts.lean`.
2. The second reviewer could not verify any of the four source summaries
   on the Fuller reading from the supplied material. The open requests
   are to quote or label the paraphrases of Synergetics 224.20 and
   224.40, explain or remove the citation of 224.13, verify the chapter
   link targets, and identify the linked book's year and edition.
3. One link on the Fuller reading points at lines 74 to 78 of
   `HalfSource.lean`, which hold the theorem. The pair list and degree
   that the sentence relies on are at lines 66 to 72.
4. Two link texts in `InformationLoss.md` say "partition text" and "patch
   text" but open review records, not the texts themselves. The status
   sentences beside them are correct.
5. Eight reading pages pin their source links to one of two commits,
   four pages to each. `Consistency.md`, `ContactModes.md`,
   `PositiveKernels.md` and `TensorReadings.md` use f8bceed.
   `InformationLoss.md`, `NetworkStability.md`, `Prediction.md` and
   `Rings.md` use 4077b70. The linked files are identical at both.
6. The passage overview lists the sources and dependencies for the Lean
   modules. The second reviewer found that `PassageReference.md` could be
   read as promising all the passages used for the contact counts and
   asked for that scope to be made explicit.
7. The second reviewer found the print-volume assignments in
   `studies/passages/README.md` unsupported by the supplied evidence,
   questioned the placement of section 000.129, and asked for citations
   by section number. The Fuller reading already cites by section number
   only.
8. The passage overview omits the indirect import of `Tetravolume`
   through `RationalSpace` and `RationalTrig`. The second reviewer also
   asked for the passage reference to link its edge-parameter sentence to
   the definition.

## What was run

- `studies/check.py` on December 24, 2026 at commit 64dd992, Lean 4.28.0
  with the pinned Mathlib: 266 companion modules compiled, both planted
  axioms were rejected, and the check reported that all companion modules
  passed. The release changes no file under `studies`.
- The staged release check passed six standalone examples, four inline
  examples and four mutation checks. The seven-contacts check rejected a
  false-contact control and reported only the three standard axioms for
  `sharpLinked`.
- The scan of the outgoing commit for private text and line endings
  reported zero new findings.
- The Lean Action CI workflow [passed on commit 3dfda23](https://github.com/DNYoussef/gcc-lean-lab/actions/runs/51636818676).

A passing run shows that the checked sources compile and pass the
recorded axiom audit. It does not show that a page describes a theorem
correctly. That is what the reviews above were for.

## Line endings

Six published files match the reviewed bytes after changing CRLF to LF.
In place of another review, the owner accepted a byte comparison against
the retained review inputs. The pair check covered those six files and
four files whose only changes were updated hashes. Eight further
hash-only updates were checked separately.
