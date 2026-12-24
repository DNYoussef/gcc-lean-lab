# What can we check about a passage?

Start with the [Carse reading](Carse.md) for the guest whose answer changes
the minutes, or the [Fuller reading](Fuller.md) for two ways to count a
turn. The questions below lead to the Lean statements. Each answer depends
on the model in that file.

## When can people continue together or decide together?

| Question | What the proof checks | Source |
| --- | --- | --- |
| When is there just one final history? | For histories partially ordered by extension, if each can reach a maximal history, exactly one maximal history exists precisely when the system is connected ignoring direction and every fork can rejoin. | [History.bridge](../../studies/passages/History.lean#L41-L42) |
| Can one rule keep accepting requests? | In a nonempty system ordered by extension, a rule that strictly advances and includes the current request exists exactly when histories connect, forks can rejoin and each history has a strict extension. | [Continuing.responseIff](../../studies/passages/Continuing.lean#L56-L58) |
| When must two voting groups agree? | Across all compatible reports of binary votes, the two sides can never certify conflicting answers exactly when every nonempty signing set allowed on the first side shares a reliable voter with every nonempty signing set allowed on the second. | [Roster.crossIff](../../studies/passages/Roster.lean#L49-L50) |
| Can one rule make every requested public distinction? | Given a nonempty action type, a rule exists exactly when each group of linked worlds can be assigned a public outcome backed by one common allowed action while separating all requested pairs. | [Voice.colourIff](../../studies/passages/Voice.lean#L52-L54) |
| Does agreement through a chosen date guarantee agreement forever? | For each chosen cutoff, cap one identifier system at that date. It matches the growing system through the cutoff, [loses a distinction at the next date](../../studies/passages/Settlement.lean#L56-L57) and admits no isomorphism with the growing system over all dates. This result concerns identifiers. | [Settlement.prefixBijections](../../studies/passages/Settlement.lean#L68-L70) |

## What can a count or measurement tell us?

| Question | What the proof checks | Source |
| --- | --- | --- |
| Can the three triangular grid families use the same number of vertices? | Choose independent Goldberg grid numbers a, b and c. The counts 2a + 2, 4b + 2 and 10c + 2 are pairwise different whenever a and b are positive, including when c is zero. | [Counts.disjointCounts](../../studies/passages/Counts.lean#L77-L79) |
| Which list covers every direction? | If the cosine must exceed four fifths, the 14 cube and octahedron directions cover the sphere while the 12 icosahedral directions miss a point. | [Cover.separation](../../studies/passages/Cover.lean#L139) |
| How many axes come from the circle crossings? | For the given 25 normals, 300 pairs give 97 distinct axes, including 72 new ones, when opposite directions count together. | [Crossings.allPairs](../../studies/passages/Crossings.lean#L66-L69) |
| How many sign patterns are distinct when rotated copies count as the same? | The eight binary positions give 43 classes under the listed rotations that preserve the short axis, with no internal piece states. | [Coupler.census](../../studies/passages/Coupler.lean#L40-L41) |
| How many folded disks cover twelve edge locations once? | Each disk supplies two arcs, so [at least six](../../studies/passages/Fold.lean#L18-L19) are needed, and the signed-vertex construction uses six without modeling thickness. | [Fold.placed](../../studies/passages/Fold.lean#L37-L38) |
| How well can an unlabeled bag of lengths predict volume? | For three ones and three twos in the file's squared-length units, 8 uniquely minimizes worst absolute error at 2 for the scaled squared volume score. | [Inventory.minimax](../../studies/passages/Inventory.lean#L121-L123) |

## Can five regular tetrahedra meet in nine pairs?

There are ten pairs. The proposed arrangement leaves just the two end
pieces apart. First count the contacts, then ask whether the solids fit.
The edge parameter in these files is half the squared Euclidean length.

| Question | What to check | Source |
| --- | --- | --- |
| Does the corner count work? | Identifying one distinct corner pair at each of nine contacts leaves eleven corners and twenty faces, the one-turn count. Each end piece has three neighbors and each middle piece four. Placement needs a separate proof. | [HalfSource.fiveTetrahedra](../../studies/passages/HalfSource.lean#L74-L78) |
| What counts as a placement? | This definition requires eleven distinct sites, nine specified meetings and disjoint ends, as used in [the size theorem](../../studies/passages/HalfConclusion.lean#L54-L56). | [HalfPattern.Assembly](../../studies/passages/HalfPattern.lean#L37-L48) |
| How can we rule out overlap beyond one corner? | Take a shared vertex on a plane. If all other vertices of the first solid lie strictly to one side and all vertices of the second lie on or beyond the plane on the other side, the closed solids meet only at that vertex. | [HalfSolids.touch](../../studies/passages/HalfSolids.lean#L68-L71) |
| Can larger end pieces work? | The coordinate construction realizes the prescribed arrangement with middle edge parameter 36 and a common larger parameter for the ends. | [HalfBuild.twoSizes](../../studies/passages/HalfBuild.lean#L77-L78) |
| Are these the intended pairs? | For any such assembly, the listed pairs meet at a corner only and the omitted pair has no point in common, even on the boundary. | [HalfBridge.exactPairs](../../studies/passages/HalfBridge.lean#L26-L29) |
| What makes two diagonals perpendicular? | Four equal cross distances between two pairs force the dot product of their difference vectors to vanish without a convexity assumption. | [HalfFrame.perpendicular](../../studies/passages/HalfFrame.lean#L94) |
| How far apart can two matching vertices be? | In two octahedral frames sharing the specified triangle, distinct matching vertices have squared separation eight thirds of the common squared edge length. | [HalfOctahedron.gap](../../studies/passages/HalfOctahedron.lean#L77-L78) |
| Could all five be the same size? | Two sizes suffice for this assembly, but one size is impossible for this pattern of contacts. | [HalfConclusion.sharp](../../studies/passages/HalfConclusion.lean#L54-L56) |

## If all five have the same size, how many pairs can meet?

Now forget the prescribed pattern. Count a pair once if it shares **any**
corner. Assume five congruent regular tetrahedra in three dimensions and
no corner common to three pieces. The upper bound applies even
when the interiors overlap.

| Question | What the proof checks | Source |
| --- | --- | --- |
| What do four mutually linked pieces force? | Choosing a common corner for each of their six pairs gives an octahedral frame under the [shared-corner assumptions](../../studies/passages/HalfLimit.lean#L15-L19). | [HalfLimit.frame](../../studies/passages/HalfLimit.lean#L59-L65) |
| How can distances replace coordinates? | Label the central tetrahedron's corners A, B, C and D. If X is one edge length from A and B, and Y is one edge length from B, their remaining distances to those corners determine how far apart X and Y are. | [HalfCoordinates.Hub.rule](../../studies/passages/HalfCoordinates.lean#L64-L70) |
| Can four steps around the central piece close up? | Four real parameters cannot cycle under the [required recurrence](../../studies/passages/HalfWheel.lean#L12), an algebraic obstruction for this rim. | [HalfWheel.noCycle](../../studies/passages/HalfWheel.lean#L45-L46) |
| Can two further contacts be one edge apart? | For the two specified triples of vertices in an octahedral frame, points at one edge length from their respective triples cannot be one edge length apart. | [HalfClique.atCorner](../../studies/passages/HalfClique.lean#L44-L47) |
| Which eight-link arrangements fail? | A central piece touching a [four-piece rim](../../studies/passages/HalfFive.lean#L29-L37) is impossible, as are four mutually linked pieces with a fifth linked to two of them. | [HalfFive.four](../../studies/passages/HalfFive.lean#L101-L109) |
| Does relabeling help? | Under the [same-size and no-triple assumptions](../../studies/passages/HalfBound.lean#L46-L47), at least three distinct unordered pairs must lack a common corner. | [HalfBound.atMostSeven](../../studies/passages/HalfBound.lean#L95) |
| Can seven pairs actually meet? | The bound is attained by [explicit coordinates](../../studies/passages/HalfSeven.lean#L14-L19) with seven single-corner meetings and no other intersections between pieces. | [HalfSeven.maximum](../../studies/passages/HalfSeven.lean#L141-L148) |

## Checking the statements

The links use file names followed by local declaration names. For example,
open the last statement and compare its upper bound for every family with
the particular family that attains it. The [passage overview](../../studies/passages/README.md#sources-and-use)
lists the source passages and proof dependencies. The [Fuller reading](Fuller.md)
uses section numbers across both books because the available transcriptions
do not establish a print volume for every passage. For the direction-covering
example, Fowler, Tarnai and Gaspar describe the cube and octahedron with
equal circumradii on page 2281, configuration (xii). See
[From circle packing to covering on a sphere with antipodal constraints](https://doi.org/10.1098/rspa.2002.0990),
*Proceedings of the Royal Society of London, Series A*, volume 458 (2002),
pages 2275-2287. The Lean comparison checks two specified direction lists.
The [companion proof check](../../studies/README.md#reproduce-the-proof-checks)
checks all 26 files together with the other studies. It checks the mathematical
statements under their hypotheses. The choice of a model remains a separate
question.
