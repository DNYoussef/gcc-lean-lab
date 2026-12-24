# Choosing a representation

Changing the clock can make a calculation exact. It takes a separate
argument to show which choices can be discarded and a third to show
what a short search will actually find.

These four standalone formalizations cover bounded growth,
threshold counts, three-score choice and
adaptive search. All numerical examples are constructed. The proofs
use elementary counting, order arguments and standard calculus.
No result depends on a solver trace or a particular scoring program.

## When a clock matches the equation

[GrowthClock.lean](GrowthClock.lean) treats growth with a ceiling of one.
The physical derivative is a rate times a clock speed times the state
times its distance below the ceiling. Ordinary time, half the square
of time and log time have speeds one, time and reciprocal time.

Inside the physical interval, differentiating the log odds cancels both
state factors (matched). Subtract rate times the clock. The difference
has zero derivative, so the mean value theorem gives the same value at
both ends (endpoint). Decode by exponentiating the final log odds and
dividing that exponential by one plus itself. For example, starting at
one half gives zero initial log odds. Under log time, rate one and a
trip from time one to two, the final odds are two to one.

The statement assumes a solution strictly between zero and one with
full derivatives throughout the closed interval, starting at time one.
It allows either rate sign and zero. It gives no existence or rounding
guarantee. The boundary example shows how totalized log at zero would
break decoding.

## Can three thresholds be met together?

[JointThresholds.lean](JointThresholds.lean) counts rows meeting three
tests. Each row contributes at most twice to the sum of the counts,
except a joint hit contributes three. Subtract twice the number of rows
and truncate at zero to get a lower bound on joint hits (lower).
Place the first group on the left and the second on the right. Cover
as much of their overlap as possible with rows failing the third test.
This attains the bound (sharp), so counts alone force a hit exactly
when their sum exceeds twice the number of rows (forced).

On twelve rows, three groups of three may be identical or disjoint.
Three groups of nine always share at least three rows. Count actual
members under the chosen tie rule. A percentile label alone need not
specify a count. The conclusion concerns only those rows.

## What can safely be removed?

[ChoiceBounds.lean](ChoiceBounds.lean) first restricts a finite menu to
valid settings meeting the error limit. Abstain if this leaves nothing.
Minimize error, work and size. Suppose a single triple of lower bounds
applies to every removed eligible setting. A retained eligible setting
matches or beats each bound and beats at least one strictly.
Every removed eligible setting loses to it. Any survivor beaten
by a removed setting also loses to that same witness. Thus every
undominated identity, including every tied copy, is preserved (preserve).
For example, scores of 1, 4 and 3 suffice against lower bounds of 1, 5
and 3 (sample).

Use fixed strictly increasing scales and minimize the largest scaled
score, then the sum. A strict improvement cannot increase the maximum
and must lower the sum. Every such pick is efficient (efficient), and a
nonempty gate admits one (recommend). Keep exact ties.

**Informal cautions outside the proofs.** One observation alone gives
no bound on its neighbors. Recomputing scales from the whole menu after
a cut can change the pick. Scales based only on the unchanged frontier
stay fixed. A price that ignores size can lose tied minimizers. Consider
two eligible settings with scores (1, 1, 1) and (1, 1, 5). Both minimize
error plus work. Removing the second keeps the frontier but loses one
of the two price minimizers.

## Will the search still find the same answer?

[SearchPath.lean](SearchPath.lean) assigns costs 0, 0, 1, 2 and 3 to
keys zero through four. Dropping key four keeps both global winners
(Toy.menu).
The search asks for four first, then zero if it saw cost three, otherwise
two. Redirect four to three. The first visit gets cheaper (Toy.menu).
The best cost in two visits rises from zero to one (Toy.changed).

A sufficient safeguard is to preserve the entire next state at each edit
and have already paid for common witnesses strictly beating both changed
proposals. Every key seen by just one run then loses to a shared key.
For transitive improvement, this preserves every undominated identity in
the visited archive at every common budget (safeEdit). Repeats consume
slots. This theorem addresses best seen, with no claim of faster search
or a guarantee about any solver's returned recommendation.

## Checking the files

Each file imports only standard libraries or Mathlib. The namespaces
are Connections.Growth, Connections.Joint, Connections.Atlas and
Connections.PathTest. Use Lean 4.28.0 with matching compiled Mathlib.
From a configured Lake project run the following command for each file,
substituting the path to that file.

    lake env lean -j1 -DwarningAsError=true path/to/ChoiceBounds.lean

SearchPath and JointThresholds also work with Lean and Std alone.
