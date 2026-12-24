# When two changes together overturn a recommendation

Suppose the recorded answer is A. Keep the prices fixed. You find another
possible result table where A loses. The two tables differ only at B and C.
A deterministic search that is correct on every table had to inspect at least one of B and C on the original run.
Until an answer differs, an adaptive search sees the same replies, asks the
same next question and eventually issues the same recommendation.

Now find a second such table whose differences are confined to D and E.
One query cannot hit both pairs. Two **distinct** keys had to be inspected.
This count uses a different hypothetical table for each pair. Their changes
need never occur together. Re-reading B cannot pay for the second pair.
[Adaptive replay](ChoiceQueries.lean#L28-L39) and
[disjoint-support bound](DisjointQueries.lean#L125-L133)

For Boolean functions, the largest number of disjoint sensitive blocks at an
input is its block sensitivity. This proof applies the standard counting
argument to a fixed answer that the chooser actually returned. The improvement
below is over counting single-key changes. No priority is claimed.
[Noam Nisan, CREW PRAMs and Decision Trees, STOC 1989, pp. 327-335](https://doi.org/10.1145/73007.73038):
section 2, p. 330 defines block sensitivity at an input, and Proposition 2.1,
p. 331 gives the counting step for certificates.

## When the pair gives a stronger bound

A has passed. B and C actually fail. In the existing three-setting example,
A beats either passing rival alone. When both pass, the three worst normalized
losses in A/B/C order are 1, 1/2 and 1. B wins. Neither individual change
invalidates A, so the single-key lower bound gives zero. The pair gives a
lower bound of **one** additional distinct query. The earlier proof already
gives the zero singleton bound and rules out zero calls. Here hitSupport
derives the same one-call requirement from the pair, and Three.attained
reuses the original attaining strategy, Interaction.probe. [noSingleton and nonempty](ChoiceQueries.lean#L239-L265)

One also suffices on this input. Inspect B. If it fails, return A whether C
passes or fails. If B passes, inspect C and return B only if C also passes.
The proof checks this strategy on every error or failure allowed in the
example. A's known result is held fixed throughout.
[Three-setting scores](TwoSettings.lean#L157-L164) and
[lower bound and attaining strategy](DisjointQueries.lean#L138-L172)

## Overlap limits what you can add

A separate example asks whether at least two of three bits are true.
All three actually read false. Flipping any pair reverses the answer.
The three adverse pairs overlap: no two can enter one disjoint packing.
Packing from these three pairs gives one. But inspecting just one bit leaves its opposite pair
untouched, so **two** distinct reads are necessary. Two suffice on this
input: read the first two, and if they disagree, read the third. Counting
each of the three pairs as a separate required query would overstate the
cost. [threePairs, voteSound and needTwo](DisjointQueries.lean#L178-L252)

## What a common answer requires

A recorded transcript leaves several tables possible. The issued action
must be admissible throughout that class. If you owe one acceptable setting,
it may still be valid when another setting ties it. Reporting the entire
winning set makes the same tie consequential. A rule promising abstention
only when the set is empty has to exclude all completions with a winner.
The argument takes the promised answer and fixed prices as given.
[certificateIff and commonOutput](DisjointQueries.lean#L9-L41)
[Accept and Exact](ChoiceQueries.lean#L95-L102) and
[allNeedTwo and abstainNeedsTwo](ChoiceQueries.lean#L165-L201)

This shares a principle with the cooperation result about people with
different records. There, chains of indistinguishable worlds can link
several observers, and one allowed action must serve their whole component.
Here one chooser has an ordered query transcript. With a fixed output, the
observed values certify it exactly when they contradict **every** completion
on which that output fails. Hitting a selected collection supplies a lower
bound. A read inside an overestimated difference set may even return the
same value on the rival table. Neither observation gives a stopping rule.
For a Boolean function the smallest number of fixed input values that suffices
at this input is its certificate complexity there. Our admissibility test
allows several correct outputs and keeps the issued answer fixed.
[Buhrman and de Wolf, 2002, sections 4.1 and 4.2](https://www.sciencedirect.com/science/article/pii/S030439750100144X)
[Common action across histories](/studies/cooperation/Carse/Cooperation.lean#L11-L34)

## Check the module

Use a checkout of the public repository `dnyoussef/gcc-lean-lab` that contains
this page and DisjointQueries.lean in `parts/connections/Connections/`, beside
ChoiceQueries.lean, ChoiceQueries.md and TwoSettings.lean. The local links
assume that layout. The root link to the cooperation study uses the repository
web view.
The repository pins Lean 4.28.0, and its lake-manifest.json pins Mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

Check the LF-normalized SHA256 digests of the proof sources.

    TwoSettings.lean  2e943a303f3043559d406df2e96cf8ae2a595dadf2c20f76f24af1a644d8b900
    ChoiceQueries.lean  a930be75a60ac68064efabe7ba1fa163470c0d13ba9bad7c598d8d019bc2560a
    DisjointQueries.lean  c7208b064b0d918e408f2d02d602e3029fe46ddd7cdf746c7c8b5c4d960463ab

From the repository root, use Lean 4.28.0 and its installed dependencies. Lake builds TwoSettings and ChoiceQueries before DisjointQueries.

~~~text
lake build Connections.DisjointQueries
lake env lean -j1 -DwarningAsError=true parts/connections/Connections/DisjointQueries.lean
~~~

The claim that three adverse majority pairs require three distinct reads is
refuted by the checked sound strategy: its entire query list on the all-false
input consists of keys zero and one. [twoCalls](DisjointQueries.lean#L209-L215)
