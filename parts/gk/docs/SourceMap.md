# From the six books to the proofs

References use the printed pages, where present. The section numbers are the preferred keys. Look up the indicated names in [the declaration index](LabAll.tsv). All unqualified names below are inside `GK`.

A proof in the shared pair of scales applies to each named specialization. The entries below highlight that correspondence. The counts in the index describe the code, not the number of distinct claims in the books.

## 1. Michael Grossman and Robert Katz, *Non-Newtonian Calculus* (1972)

| Printed location | Formal result | Useful names |
|---|---|---|
| Chs. 1–4, pp. 3–31 | Four choices of identity and exponential scales, conversion of ordinary derivatives and integral formulas | `classical`, `geometric`, `geometric_hasD_iff`, `log_input_iff`, `bigeometric_hasD_iff`, `anageometric_integral` |
| Ch. 5, pp. 32–37 | Generated fields on the range, encoded order and arithmetic, geometric operations | `ofGenerator`, `Number`, `Number.ringIso`, `Number.orderIso`, `geo_add`, `geo_mul` |
| §§6.1–6.3, pp. 38–41 | Unique arithmetic isomorphism, punctured limit of gradients, uniformity from equal increments, comparison definition of tangent | `Number.change_unique`, `hasD_iff_limit`, `isUniform_iff`, `hasD_iff_tangent` |
| §§6.4–6.7, pp. 41–44 | End-inclusive averages, left sums, discrete and continuous Basic Theorems, reconstruction, FTC I and II | `Partitions.tendsto_average`, `Partitions.tendsto_integral`, `discrete_basic`, `basic`, `reconstruct`, `firstFTC_interior`, `secondFTC` |
| §§6.8–6.10, pp. 44–48 | Transformation of all operators under re-encoding, mean value theorem | `coord_lift`, `transport_hasD`, `transport_integral`, `transport_average`, `transport_gradient`, `mean_value` |
| Chs. 7–8, pp. 52–65 | Signed quadratic and reciprocal generators, three variants of each calculus, exceptional behavior at zero | `hasD_quadratic`, `hasD_anaquadratic`, `hasD_biquadratic`, `hasD_harmonic`, `hasD_anaharmonic`, `hasD_biharmonic`, `harmonic_nat_limit` |
| Ch. 9, pp. 66–74 | Invariance under graph translations in the chosen arithmetic | `shift_apply`, `shift_gradient`, `shift_hasD_iff` |
| §§10.2–10.6, pp. 75–82 | Plane geometry, least squares, discrete trends and the real Banach-space connection | `Fit.distance_formula`, `Fit.existsUnique_best`, `Fit.slope_eq_weighted_trend`, `hasD_iff_hasFDerivAt`, `integral_eq_bochner` |
| §10.7, p. 83 | Average limit for the printed sequence of generators and counterexamples for the other two operators | `Limit.beta`, `Limit.tendsto_beta_average`, `Limit.not_tendsto_beta_derivative`, `Limit.not_tendsto_beta_integral` |

The reciprocal generator fixes zero. It reverses the ordinary order on positive arguments. The signed square root and reciprocal maps each have a generated derivative of 1 at zero despite failing to have an ordinary derivative there. See `quadratic_derivative_at_zero` and `harmonic_derivative_at_zero`.

## 2. Michael Grossman, *The First Nonlinear System of Differential and Integral Calculus* (1979)

| Printed location | Formal result | Useful names |
|---|---|---|
| §§2.2–2.5, pp. 17–22 | Exponential functions, constant rate characterization, logarithmic derivative and powers | `geometric_uniform`, `constant_geometric_iff`, `geo_gradient`, `hasD_geometric`, `geo_hasD_pow` |
| §2.5, p. 21 | Iteration, fixed point exp(exp x), second derivative of exp(−x²) | `coord_iterate_D`, `double_exp_geometric`, `gaussian_second_value` |
| §§2.6–2.11, pp. 22–28 | Geometric average and exponential integral, their multiplicative laws and the shared FTC | `geometric_average`, `geometric_integral`, `geo_integral_mul`, `geo_integral_pow`, `basic_D`, `secondFTC` |
| Chs. 3–8, pp. 29–74 | Exponential arithmetic, graph translations, geometry, centroid and least squares | `Number.change`, `shift_hasD_iff`, `Fit.centroid_strict_min`, `Fit.exponential_fit`, `Fit.isBest_iff_coord` |
| §§9.2–9.3, pp. 75–77 | Relative rate, 64-to-216 example and generated complex arithmetic | `HasRelativeD`, `relative_iff`, `growth_64_216`, `ComplexPlane.exponential_mul` |

## 3. Jane Grossman, Michael Grossman and Robert Katz, *The First Systems of Weighted Differential and Integral Calculus* (1980)

| Printed location | Formal result | Useful names |
|---|---|---|
| §§2.1–2.6, pp. 11–20 | Positive density, cumulative mass, weighted samples, relative derivative, uniform functions | `Weight.mass_pos`, `Weight.strictMono_primitive`, `Weight.hasD_iff_tendsto_gradient`, `Weight.hasD_const_iff` |
| §§2.7–2.10, pp. 21–28 | Finite and continuous Basic Theorems, both mean value theorems, both FTC, worked definite integral | `Weight.discrete_basic`, `Weight.basic`, `Weight.meanValue`, `Weight.average_meanValue`, `Weight.firstFTC_interior`, `Weight.secondFTC`, `Weighted.quadratic_example` |
| §§2.11 and 3.12, pp. 29 and 49 | Absorbing a weight by changing the input generator when cumulative mass is onto | `Weight.primitiveIso`, `Weighted.reparam`, `Weighted.hasD_iff_reparam`, `Weighted.integral_reparam` |
| §§3.1–3.11, pp. 31–48 | General generated-weight correspondence and weighted calculus for the two scales | `Weighted.ofDensity`, `Weighted.hasD_iff`, `Weighted.basic`, `Weighted.firstFTC_interior`, `Weighted.secondFTC` |
| §3.13, pp. 49–51 | Weighted geometric specialization with ordinary density log w | `Weighted.logWeight`, `Weighted.geometric_average`, `Weighted.geometric_D`, `Weighted.geometric_integral` |

The weight stored in `Weight` is the positive real density in decoded coordinates. `Weighted.ofDensity` accepts the book's original, encoded weight with a continuity and positivity proof. A constant density of 1 gives the unweighted operators. The reparametrization theorems keep the onto hypothesis separate from positivity.

## 4. Jane Grossman, *Meta-Calculus: Differential and Integral* (1981)

| Printed location | Formal result | Useful names |
|---|---|---|
| §§2.2–2.4, pp. 11–14 | Two positive continuous weights, measure, left change sums and the smooth Stieltjes formula | `Weight.mass`, `Meta.change`, `Partitions.tendsto_metaChange`, `Partitions.tendsto_stieltjes` |
| §§2.5–2.8, pp. 14–19 | The primitive W of u/v, uniform functions, derivative from the gradient limit and mean value theorem | `Meta.W`, `Meta.hasD_iff`, `Meta.hasD_constant_iff`, `Meta.hasD_exp_W`, `Meta.mean_value` |
| §§2.9–2.12, pp. 20–26 | Two sampling procedures, partitions, Basic Theorem, change recovery | `Partitions.two_weighted_limits`, `Meta.gradient_partition`, `Meta.basic_of_hasD`, `Meta.secondFTC_of_hasD` |
| §2.13, pp. 27–28 | The surviving factor v in the first FTC, and the identification of integrated rate with weighted change | `Meta.firstFTC`, `Meta.secondFTC`, `Meta.hasD_corrected_integral` |

Here v is evaluated at the argument t. The change is the integral of v(t) times the derivative of the path. The formula involving the value v(f(t)) would describe a different system. The direct limit predicate `Meta.HasD` includes the smoothness assumption in the text. For applications prefer the certificate-based forms of the Basic Theorem and second FTC.

## 5. Jane Grossman, Michael Grossman and Robert Katz, *Averages: A New Approach* (1983)

| Printed location | Formal result | Useful names |
|---|---|---|
| Chs. 1–3, pp. 3–33 | Sample means with multiplicities, weighted arithmetic and geometric means, AM–GM, power family and sigmoidal addition | `Means.weighted`, `Means.weightedOf`, `Means.weighted_geometric_le_arithmetic`, `Means.mean_power`, `Means.tendsto_power_mean`, `sigmoidal_add` |
| Ch. 4, pp. 34–45 | Means of functions, mass, alternative sampling limits and uniqueness from constants, monotonicity and interval splitting | `Means.average_exists`, `Means.generated_average_unique`, `Means.generated_weighted_average_unique`, `Partitions.tendsto_weighted_average` |
| Ch. 5, pp. 46–51 | Balance and least-squares criteria for the choice of an average | `Means.weighted_iff_balance`, `Means.weighted_iff_minimizes` |
| §§6.2–6.4, pp. 53–56 | Identity averages as symmetric means, strict internality under continuity conditions, all eleven table entries | `Means.starMean_symm`, `Means.starMean_mem_Ioo`, names below |

For the table, **L** means the classical generator, **E** the exponential generator and **H(p)** the root generator `Means.rootScale p hp`. The input and output of an identity function may require a subtype inclusion or a total extension on the positive interval.

| Input | Output | Theorem in GK.Means |
|---|---|---|
| L | L | `arithmetic_pair` |
| E | E | `bigeometric_pair` |
| H(p) | H(p) | `power_pair` |
| E | L | `logarithmic_pair` |
| E | H(p) | `log_power_pair` |
| L | E | `identric_pair` |
| H(p) | E | `power_log_pair` |
| L | H(p), p ≠ −1 | `linear_power_pair` |
| H(p) | H(q), q = s − p | `power_power_pair` |
| H(p), p ≠ −1 | L | `power_linear_pair` |
| H(−1) | L | `harmonic_linear_pair` |

Parameters of H must be nonzero. The general two-parameter formula requires p + q ≠ 0. The additional theorem `opposite_power_pair` handles q = −p. Several formulas are proved for $0<x<y$, with the reversed order obtained by symmetry.

## 6. Michael Grossman, *Bigeometric Calculus: A System with a Scale-Free Derivative* (1983)

| Printed location | Formal result | Useful names |
|---|---|---|
| §§2.2–2.5, pp. 21–26 | Power laws, their gradients, rate as exponentiated elasticity, invariance under independent rescaling | `bigeometric_uniform`, `constant_bigeometric_iff`, `bigeometric_hasD_iff`, `bigeometric_elasticity`, `bigeometric_scale_free` |
| §§2.6–2.11, pp. 27–35 | Averages, integrals, change of variables, the self-derivative of exp and its integral | `bigeometric_integral`, `exp_bigeometric`, `exp_bigeometric_integral`, `mean_value` |
| Chs. 3–7, pp. 36–81 | Generated arithmetic, tangency, distances, translated vectors, orthogonality and centroids | `geo_lt`, `hasD_iff_tangent`, `Fit.distance_triangle`, `Fit.distance_translate`, `Fit.pythagoras`, `Fit.centroid_strict_min` |
| Ch. 8, pp. 82–88 | Regression using squared log residuals, power fit, centroid and residual product | `Fit.loss_geometric`, `Fit.bigeometric_fit`, `Fit.fitted_centroid`, `Fit.fitted_ratio_product` |
| §9.2, pp. 89–90 | Generated complex field, imaginary unit, product and modulus | `ComplexPlane.I_sq`, `ComplexPlane.bigeometric_mul`, `ComplexPlane.modulus_mul` |

## Consequences developed in the formalization

These results follow from the definitions and theorems. No claim of historical priority is made.

**The trend question on p. 81.** For $n+1$ data points at $x_i=a+i d$, with $n\ge1$ and $d\ne0$, the slope of the least-squares line equals

$$
\frac{\sum_{i=0}^{n-1}(i+1)(n-i)(y_{i+1}-y_i)/d}
     {\sum_{i=0}^{n-1}(i+1)(n-i)}.
$$

`Fit.slope_eq_weighted_trend` proves the formula using the normal equations. With four equally spaced points the weights are 3, 4, 3. On a unit grid, observations (0,1,1,1) and (0,0,1,1) have the same adjacent differences in a different order. The fitted slopes are 3/10 and 4/10. Thus the answer depends on what counts as an average. Position-dependent weights work, and no permutation-invariant function of the differences alone can work for all samples. The latter obstruction is `Fit.no_symmetric_trend`.

**Path dependence.** For $a<b$ and positive continuous densities u and v, `Meta.gradient_endpoint_iff` takes paths with a two-sided derivative at every point of $[a,b]$, including the endpoints, and with derivative continuous on that interval (`Meta.SmoothOn`). All pairs of such paths with matching endpoints have the same meta-gradient exactly when v is constant on $[a,b]$. If v varies there, `Meta.centeredPath` gives a continuously differentiable path whose derivative is v minus its arithmetic average over the interval. It has zero net endpoint change and strictly positive weighted change. Adding a multiple of that path to a straight line realizes any prescribed gradient and any two endpoint values. See `Meta.exists_prescribed_gradient`.

**Limit of calculi.** In the family of §10.7, the generator is the identity for negative numbers and the $(n+1)$st power for nonnegative numbers, with indexing starting at zero. For positive continuous f on $[a,b]$, $a<b$, the corresponding average converges to the geometric average. The integral is the average times $(b-a)^{n+1}$. The limit equals the geometric integral exactly for $b-a=1$. The derivative tends to zero at every ordinary differentiability point of a positive function. See `Limit.beta_integral_factor`, `Limit.tendsto_beta_integral_iff` and `Limit.tendsto_beta_derivative_zero`.

**Reusable extensions.** The integration by parts and substitution formulas, the existence and uniqueness proof for prescribed continuous derivatives, the two-sided weighted power-mean limit and the Lipschitz estimate for left sums are provided for further work.

## Limits of coverage

- This is a thematic formalization of the six supplied texts. The historical essays, advice about choosing physical models, drawings, many numerical illustrations and some auxiliary claims have no separate formal counterpart.
- Theorems use explicit domains. On a closed interval, differentiating the integral is proved in the interior, or with the extra local hypotheses needed for two-sided differentiation. A general one-sided endpoint API is not included.
- Smooth Stieltjes formulas are proved in the settings used here. General integrators of bounded variation, discontinuous weights and the optional closed-endpoint extension of sigmoidal addition are outside this release.
- The finite-sample generated mean and the two-input identity average are different constructions. The proposed canonical extension in *Averages* §6.5 is left unresolved. Suggestions about new calculi, higher-dimensional models and Taylor theories in the concluding chapters are research directions. They are not assumed as axioms.
