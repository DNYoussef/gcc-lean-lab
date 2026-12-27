# Review record for the sixteen questions added on December 24, 2026

Commit e09a4d2 added sixteen Lean files and their reading pages under
`parts/connections/Connections`, and sixteen links in
`parts/connections/README.md`. This record says how they were reviewed,
what the reviews found, and what is still open.

The review decisions and the local build results below are reported from
retained release records. The review packets, the reviewers' answers, the
audit and the local build logs are not in this repository, so a reader
cannot confirm them from it.

## What was checked by machine

- All sixteen Lean files compile with Lean 4.28.0 and the pinned Mathlib.
  The recorded builds show no warnings from these files.
- The axiom audit passed on 109 Connections modules and 10 GccLeanLab
  modules, covering 3794 declarations, including 2538 theorems. It
  reported only `propext`, `Quot.sound` and `Classical.choice`. The
  [CI run on e09a4d2](https://github.com/DNYoussef/gcc-lean-lab/actions/runs/51682521067)
  passed and printed the same counts.
- Seven Lean files had stray carriage returns removed before release. One
  of the seven, `MovingScale.lean`, also had two doc comments corrected
  after the first review round. The corrected file was in the second
  round, where the first reviewer approved its packet and the second asked
  for changes. No declaration, proof or name changed in any of the seven.
- A comparison on December 26, 2026 found that all sixteen Lean files and
  their pages at e09a4d2 have the same SHA-256 digests as in the retained
  input of their packet's last review. It did not cover the sixteen links
  added to the README.

The recorded builds show that Lean accepted the checked source files.
They do not show that a page describes a theorem correctly. That is what
the reviews were for.

## How the pages were reviewed

The sixteen topics were grouped into twelve packets. Each packet contained
Lean files, their reading pages and supporting build receipts. Two
reviewers read the same snapshot separately under a no-tools instruction.
Reviewer requested claude-opus-5-6 high and reviewer requested
claude-fable-5-2 high. An independent audit then classified every finding
against the files. Auditor requested gpt-6.2-sol high. Actual served
identities unverified.

First round, twelve packets:

- The first reviewer approved ten and asked for changes on two.
- The second reviewer asked for changes on all twelve.
- The audit classified 57 findings. Ten showed a false statement in a
  published file and three showed a statement the Lean did not support.
  Twenty-four were correct requests for more rigor or clarity, nineteen
  concerned only unpublished receipts, and one was mistaken.

The authors addressed all thirteen findings of false or unsupported
published text. The corrections touched `FixedScore.md`,
`MovingScale.md`, `MovingScale.lean`, `SharedOrdering.md`,
`CommonScale.md`, `ScalePeeling.md`, `RoundingTie.md` and `TenScales.md`.
The six affected packets were reviewed again.

Second round, six packets:

- The first reviewer approved all six.
- The second reviewer approved one and asked for changes on five.
- The audit confirmed the corrections and classified the twenty new
  findings: thirteen requests for rigor or clarity and seven about
  unpublished receipts. None showed a false or unsupported statement.

## Why packets with an open request for changes were published

For this release, the owner required the first reviewer's approval of the
same snapshot. The second reviewer's request for changes could be
accepted when the audit ruled that none of that reviewer's findings showed
a false or unsupported statement in a published file. The exceptions apply
only to the recorded reviews for this release. One packet, `TenScales`,
has two approvals. The other eleven were published under that rule.

## Open items

The second reviewer asked for the changes below. The audit ruled that none
of these requests showed a false or unsupported statement in a published
file. It judged the reviewers' findings and the corrections. It does not
certify every sentence on the pages.

- Replay sections. `FixedScore`, `MovingScale` and `ScalePeeling` give
  expected source digests and leave comparison to the reader.
  `FixedScore` already tells the reader to check the file first and names
  `sha256sum`. The reviewer asked for digest checks in the replay
  instructions and a source digest for `ThreeRankings`, `NineScales`,
  `SumWeights` and `RoundingTie`. `RoundingTie` and `SumWeights` could
  identify the checkout more precisely. `RoundingTie` already says that
  the recorded check used imports that were built beforehand. It could
  also give the Mathlib revision and say that the check ran in an isolated
  checkout, without rebuilding or verifying the dependency cache.
- `FixedScore`. The page could label the caveat about unattainable bounds
  and correlated answers as a hand deduction, specify how work below one
  is scored, and state that the Lean score type is in the base universe.
- `MovingScale`. The checklist could repeat that each column needs the
  actual minimum and maximum for that completion. Lean accepts enclosing
  bounds and does not require the endpoints to be attained.
- `SharedOrdering`. The page splits the word "Pareto-preserving" at a line
  break.
- `ScalePeeling`. If no real-valued scores satisfy the comparisons, the
  natural-score premise of the linked theorem follows, because a
  natural-score solution is a real-score solution. The page states that
  inclusion but does not spell out this consequence.
- `RoundingTie`. The public replay does not reproduce the recorded solver
  rows, the frontier and ranking claims, or the separate check of
  binary64 spacing and decimal display. The `witness` doc comment should
  say that the lower endpoints satisfy the comparison and rounding-cell
  conclusions.
- `HingeInformation`. The page could state and prove locally that a rule
  must choose a permitted command for each starting side from its report.
  Starts with the same report must receive the same command.
- `OddsOptimum`. The page could identify the checkout revision and say
  that agreement with the earlier study rests on comparing definitions.
  The two deliberate comparisons are false. The recorded controls do not
  establish the promised diagnostic count or lines 190 and 191.
- `FutureOptions`. The counting link could start at line 122 to include
  the tally definition and the supporting lemma. The lemma starts at line
  127 and its induction at line 132.
- `ChoiceQueries` and `DisjointQueries`. The reviewer asked for a Lean
  theorem that `Tie.choose` in `ChoiceQueries` reads both keys and
  abstains when both settings fail. The lower bound of two calls and the
  separate one-call run of `Interaction.probe` are already proved. The
  reviewer also asked for a full survey citation in both pages, including
  title, journal and page range.
- `ThreeRankings` and `NineScales`. `ThreeRankings` gives a conditional
  construction. The reviewer asked the page to report the separate
  certificate check on unpublished inputs, link the related
  `SharedOrdering` declarations, and use "scheduled operations"
  consistently. The Lean doc comment for `Preserves` could spell out that
  a single-axis gain requires a strict score improvement.
- `SumWeights`. The refitted maxima and sums follow by direct arithmetic
  on the rows in the Lean file. The linked theorem certifies the two
  pairwise wins. The reviewer asked for a separate Lean lemma certifying
  that the refitted maxima tie within each pair.

For `TenScales`, a separate check shows that ten rules suffice for the
listed rivals. The release leaves sufficiency for the full exercise open.

## Data

Several pages use unpublished data tables. The Lean files include
selected numerical inputs, sometimes as scaled integers, for the
comparisons they check. The public files do not establish the source
measurements or reproduce the full solver runs and rankings.
