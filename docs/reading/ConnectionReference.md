# Which connections survive a change of model?

Start with the question you need answered. Each entry links to one declaration in the [connected studies](../../studies/connected/README.md).
Labels give the file name and declaration name. The Lean namespace may differ.
Read the hypotheses above the declaration too. A matching formula transfers a conclusion only when the new inputs obey the same assumptions.

## Can a different weighting reverse my choice?

- [TaskWeights.tie](../../studies/connected/Matching%20equations/TaskWeights.lean#L82) - When total gains exceed total losses and both are positive, setting the weight cap to gains divided by losses permits a tie but no reversal. The minimum weight is one.
- [ContinuousWeights.negative_iff](../../studies/connected/Matching%20equations/ContinuousWeights.lean#L18) - For a continuous difference on the real line and a cap of at least one, continuous weights between one and the cap can make the integral over a fixed interval negative exactly when the cap times the losses exceeds the gains.
- [PairLimit.reversal](../../studies/connected/Matching%20equations/PairLimit.lean#L39) - For the specified smooth pair, a shared rescaling can make the first gradient smaller than the second exactly when the positive area of the weighted derivative difference is less than the cap times the negative area in magnitude. The ratio cap is at least one and input mass stays fixed.
- [CommonScale.stable_order](../../studies/connected/Matching%20equations/CommonScale.lean#L262) - For two continuously differentiable functions on the real line, compare their gradients on an interval of positive length. The first gradient stays at most the second under every common positive continuous multiplier preserving input mass exactly when the local weighted derivatives have that order throughout the interval.
- [FixedMeasures.gradient_identifies_weights](../../studies/connected/Matching%20equations/FixedMeasures.lean#L77) - Fix the weight ratio and total input mass. Matching gradients on every smooth test then identifies both weights on the interval.
- [ChangeBound.gradient_bound](../../studies/connected/Matching%20equations/ChangeBound.lean#L59) - For continuously differentiable paths with matching endpoints and a continuously differentiable, nondecreasing output weight, multiply uniform path error by the weight rise and divide by input mass to bound gradient error.
- [GridBound.equal_grid_min](../../studies/connected/Matching%20equations/GridBound.lean#L115) - Equal spacing minimizes the sum of squared step lengths for fixed endpoints and a fixed positive step count. This concerns the bound's grid term.

## When can a few readings settle the answer?

- [HiddenPath.hidden_path](../../studies/connected/Matching%20equations/HiddenPath.lean#L119) - With a weight that varies on the interval, a continuously differentiable path can vanish with its derivative at both endpoints and every point in a finite sample yet produce any prescribed weighted change.
- [HistoryDecision.unbounded_error](../../studies/connected/Matching%20equations/HistoryDecision.lean#L63) - When the weight varies on the interval and paths have no common slope bound, even deterministic adaptive sampling of values and slopes has unbounded worst-case error for the weighted change at any fixed finite budget.
- [TangentTest.possible_iff](../../studies/connected/Matching%20equations/TangentTest.lean#L65) - In the log-coordinate example the fixed rival's slope exceeds the tangent's by g > 0. Some positive step makes the tangent win for every allowed noise exactly when the nonnegative noise bound is below `g^2/16`. In that case `g/4` works (`quarter_iff`).
- [MetaStep.possible_iff](../../studies/connected/Matching%20equations/MetaStep.lean#L106) - For the specified derivative profile, assume positive slope gap g and positive curvature parameter K. If the input mass `g/(4*K)` is reachable, some endpoint with positive input mass lets the base slope beat the rival for every allowed noise exactly when the nonnegative noise bound is below `g^2/(16*K)`.
- [RigidityTransfer.sharp](../../studies/connected/Matching%20equations/RigidityTransfer.lean#L65) - For the specified five bar readings, the first reading plus one estimates a missing squared distance within twice the nonnegative parameter in any dimension.
- [RigidityInterval.one_bit](../../studies/connected/Matching%20equations/RigidityInterval.lean#L106) - In the planar version, one bit giving the sign class of the height resolves the missing squared distance exactly.
- [IntervalMessages.optimal](../../studies/connected/Matching%20equations/IntervalMessages.lean#L28) - To cover an interval with a positive number of guesses, their count times the allowed absolute error must reach the half-width. This also suffices.
- [ObserverMessages.three_dimensional_messages](../../studies/connected/Matching%20equations/ObserverMessages.lean#L11) - For the specified three-dimensional placements, the sender sees the placement and has at least one message available. The message count times the error allowance must reach twice the nonnegative parameter, which also suffices.

## When do repeating and pooling change a score?

- [RepeatedReports.pooled](../../studies/connected/Matching%20equations/RepeatedReports.lean#L33) - For positive smoothing width, subtract width times log copy count from each replicated score to recover one vote per class. The nonempty copy groups must be known.
- [CopyGap.unequal](../../studies/connected/Matching%20equations/CopyGap.lean#L54) - For a nonempty finite set with positive factors, width and log coefficient, the common factor cap gives a pooled bound. Equality holds exactly when every factor reaches the cap and every local bound is tight.
- [DirectSumGap.zero_iff](../../studies/connected/Matching%20equations/DirectSumGap.lean#L56) - With positive block norms and the stated bounds, zero gap is equivalent to local equality and agreement of the two score weightings with normalized squared factors.
- [SoftDisagreement.gap_zero_iff](../../studies/connected/Matching%20equations/SoftDisagreement.lean#L88) - When a third score never exceeds the sum of the first two, equality in the pooled comparison requires both pointwise equality and matching normalized weights.
- [LogisticArea.plus_eq](../../studies/connected/Matching%20equations/LogisticArea.lean#L50) - Add the integrated logistic tail at the score difference to the first score. For positive width this gives the two-score smooth maximum.
- [LogisticLaw.affine_max](../../studies/connected/Matching%20equations/LogisticLaw.lean#L53) - With centered integrable logistic noise, the expected maximum of two affine responses has smoothing width multiplied by their positive slope difference.
- [SharedLaw.expected_envelope](../../studies/connected/Matching%20equations/SharedLaw.lean#L10) - For one shared, centered, integrable logistic input with positive scale, the expected three-line envelope equals the shared curve for every nonnegative envelope parameter t.
- [ThirdLine.no_fit](../../studies/connected/Matching%20equations/ThirdLine.lean#L49) - No fixed positive pooling width and constant shift reproduce that shared curve over the entire nonnegative half-line.
- [ThreeScores.increasing](../../studies/connected/Matching%20equations/ThreeScores.lean#L9) - For three scores consisting of two zeros and one variable, the positive-width smooth maximum strictly increases with the variable, even below zero.
- [TailSteps.atom](../../studies/connected/Matching%20equations/TailSteps.lean#L84) - In a finite distribution with no mass strictly inside either adjacent interval, the jump in the two negative gradients recovers the mass at their common endpoint.

## Which changes preserve the constraints?

- [ArbitraryTransfers.edge_iff](../../studies/connected/Matching%20equations/ArbitraryTransfers.lean#L63) - A total-preserving reallocation within individual intervals and movement caps exists exactly when each intersection is nonempty and both families of subset tests hold.
- [Coalition.successOnly](../../studies/connected/Matching%20equations/Coalition.lean#L81) - For the stated success-only retention rule, increasing value changes surplus by the gain times one minus the probability parameter.
- [RetentionInformation.reversal](../../studies/connected/Matching%20equations/RetentionInformation.lean#L51) - At probability one half, keeping half in either outcome and keeping everything only on success give the same retained share and surplus. At three quarters the shares differ and the surpluses have opposite signs in this example.
- [RetentionProbes.capped_optimum](../../studies/connected/Matching%20equations/RetentionProbes.lean#L85) - Allow at least two indices, a positive share cap at most one and an arbitrary common offset per report. With independently selectable shares, a target error below one half is attainable exactly when the nonnegative noise bound is at most the cap times the target error.
- [SaturationAndOdds.carry_minimax](../../studies/connected/Matching%20equations/SaturationAndOdds.lean#L73) - For priors from one third to two thirds, the best fixed odds multiplier **among those at least one third** is one third. Its worst absolute log-odds error against halving the prior is log(4/3), reached at two thirds. For a check outside this range, use 5/16. By `carry_ratio` the odds ratio rises from 25/32 to 5/4, giving a smaller worst error of log(32/25).
- [Stretch.cubic_mismatch](../../studies/connected/Matching%20equations/Stretch.lean#L58) - For positive masses, a nonzero cubic term at nonzero stretch prevents the linear relative-motion equation from fitting the stated accelerations.

## Can four directions use one coordinate frame?

- [SeparateFrames.four_small](../../studies/connected/Matching%20equations/SeparateFrames.lean#L27) - Allow four separate determinant-one frames and the product of transformed squared lengths for four nonzero rows can be made arbitrarily small.
- [SharedFrame.realize](../../studies/connected/Matching%20equations/SharedFrame.lean#L57) - For a shared frame, the stated independence and opposite-sign conditions let one frame attain the squared product of the two selected determinants.
- [FourRows.canonical_min](../../studies/connected/Matching%20equations/FourRows.lean#L72) - In the canonical four-row family with two positive parameters, the attained minimum over determinant-one frames is the square of their sum.
- [PairProducts.rescale](../../studies/connected/Matching%20equations/PairProducts.lean#L63) - Rescale the rows by nonzero factors. All three absolute paired determinant products change by the same positive multiplier.
- [Points.height](../../studies/connected/Matching%20equations/Points.lean#L33) - For four integer rows, height means the largest of the three paired products. This is a definition.
- [PrimitiveRows.pairwise](../../studies/connected/Matching%20equations/PrimitiveRows.lean#L54) - For rows meeting the `Good` conditions defined in Points.lean, the three products are pairwise coprime. Integer coordinates alone do not supply those hypotheses.
- [CanonicalRows.from_sum](../../studies/connected/Matching%20equations/CanonicalRows.lean#L12) - Two positive coprime integers yield four admissible rows of height equal to their sum, with product equal to the two integers times that sum.
- [LiftRows.attained](../../studies/connected/Matching%20equations/LiftRows.lean#L36) - For admissible integer rows viewed over the reals, the shared-frame cost reaches its minimum at the square of the defined height.

## When has a record revealed enough?

- [RecordIdentity.record_chain](../../studies/connected/Adelic%20Evidence/RecordIdentity.lean#L38) - For the specified joint law, entropy equals the first record's entropy plus uncertainty in the second given the first.
- [InformationInRefinement.uniform_threshold](../../studies/connected/Adelic%20Evidence/InformationInRefinement.lean#L103) - For positive family parameter m and uniform sites, residual uncertainty about the key vanishes exactly at or beyond the designated depth.
- [GroupedRecords.crystal_area_threshold](../../studies/connected/Adelic%20Evidence/GroupedRecords.lean#L99) - With m positive and sites uniform, the grouped conditional area has the same cutoff for the given grouping.
- [Endpoint.crystal_endpoint](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/Endpoint.lean#L47) - With m positive, any positive normalized site law gives the area as a difference of residual uncertainties, with the same depth cutoff.
- [LocalRecords.crystal_threshold](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/LocalRecords.lean#L83) - Under the distance laws, the distance between key and painted readings for sites with positive family parameter m vanishes exactly at or beyond the depth.
- [Readings.paired](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/Readings.lean#L27) - Pair two readings by evaluating both on the same input. This definition imposes no independence.
- [ConditionalTriangle.conditional_triangle](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/ConditionalTriangle.lean#L125) - Uncertainty in a first reading given a third is bounded by going through a second reading and adding the two conditional uncertainties.
- [Determined.reverse_refinement](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/Determined.lean#L10) - If the first reading determines the second and both have equal entropy, the second also determines the first on this finite uniform source.

## Why can two distances disagree?

- [DistanceLaws.DistanceLaws](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/DistanceLaws.lean#L10) - The structure requires symmetry, nonnegativity, triangle, nested and uniform bounds, and a replication bound. It does not demand that zero distance identify equal labels.
- [NestedDistance.nested_agreement](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/NestedDistance.lean#L71) - When one reading determines another, every pair of admissible distances gives the same value.
- [ExampleDistance.entropyDistance_zero](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/ExampleDistance.lean#L48) - For one admissible choice, equal entropy alone gives zero distance, even without a refinement assumption.
- [UpperDistance.upper_bound](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/UpperDistance.lean#L63) - The specified upper distance bounds every admissible distance for any pair of readings on the same finite nonempty source.
- [SharpDistance.rows_columns](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/SharpDistance.lean#L57) - On the four Boolean pairs, reading the first or second coordinate gives different distances under the two constructions.
- [FourCorners.endpoints](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/FourCorners.lean#L126) - For the row and column example, the corner test allows zero distance and also a distance whose square is twice log two. The witnesses use different laws.
- [VariationDistance.model](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/VariationDistance.lean#L34) - The square root of variation of information, a textbook quantity, satisfies every distance rule for all readings of a finite nonempty uniform source.
- [VariationDistance.four_corners](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/VariationDistance.lean#L61) - For that distance and any four readings taken in cyclic order, the two squared diagonals total at most the four squared sides. The proof uses strong subadditivity.
- [RectangleError.midpoint_bound](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/RectangleError.lean#L80) - For six lengths close to those of a unit square, the assumed quadrilateral inequality limits the midpoint term. The theorem assumes that inequality and errors at most one.

## How do finite copies control the distance bounds?

- [CopyMoments.variance_copies](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/CopyMoments.lean#L103) - The variance of the defined information quantity scales linearly with the number of product copies. Repeating a single observed outcome is a different operation.
- [CellCounts.cell_counts](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/CellCounts.lean#L7) - The size of the product source factors into two positive integers. The log of the first approximates copy entropy from below within the log of the original source size.
- [SortedCells.sorted_cells](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/SortedCells.lean#L16) - When cell count times cell size equals source size, equal cells can cover every reading class with at most two cells' worth of extra space.
- [CellEntropy.uniform_entropy](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/CellEntropy.lean#L79) - Equal positive cell sizes on a uniform source give entropy equal to the log of the number of cells.
- [ReadingError.cell_error](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/ReadingError.lean#L30) - Under the cover and entropy conditions, adding the cell label increases entropy by at most log three plus the square root of information variance.
- [ReplicaBound.equality](../../studies/connected/Shtukas%20and%20Tensor%20Geometry/ReplicaBound.lean#L55) - For nonnegative d, c and L, assume the block estimates at every positive integer scale m and the reverse bound that F minus G is at least d squared. Then the difference equals d squared. The estimates multiply the difference by the fourth power of m.
