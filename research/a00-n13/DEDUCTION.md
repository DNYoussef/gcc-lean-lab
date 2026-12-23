SOURCE d4052cae98739f2e80e37e0ef21ea1e0910514e5b75b2e2e3c13a128729015c9
Periodic-torus crossover for resistance and spectral-gap bounds

On uniform periodic tori, dimension two is the first dimension where the ratio of 8/R to 2 times the gap vanishes as the side length grows. Changing the reference law can make that ratio approach one in every dimension.

Let E be the sum of squared differences over unit-conductance edges, R the resistance diameter, and gap the infimum of E divided by variance under the reference law. The ratio is 4/(R gap).

**Lean target.** For every integer dimension d >= 1, there exist positive constants c and C such that for every integer side length n >= 3, the uniform periodic torus has ratio between c and C times the following scale. The scale is 1 in dimension one, 1/log n in dimension two, and n^(2-d) in higher dimensions.

**Proof.** Write N = n^d. Each coordinate shift multiplies a Fourier character by its phase, so the counting-measure Laplacian has eigenvalues lambda_k = 4 sum_j sin^2(pi k_j/n). Uniform variance divides the squared norm of a centered function by N. Thus gap is N times the smallest nonzero eigenvalue, of order N/n^2.

Solving for the voltage under unit current from x to y gives the resistance as the sum of squared Fourier character differences divided by N lambda_k over nonzero k. The characters have modulus one, so each squared difference is at most four and averages to two over y. Hence R lies between two and four times the sum of reciprocal nonzero eigenvalues divided by N.

For centered frequencies with maximum coordinate magnitude r, the sine bounds give eigenvalues of order r^2/n^2. There are order r^(d-1) such frequencies, by subtracting consecutive lattice cube counts. Consequently R gap has the order of the sum of r^(d-3) up to floor(n/2), giving the stated scales.

**Negative test.** Mix the balanced law on a resistance-diameter pair with the uniform law, giving the latter weight 1/n. A minimizing unit-voltage function has energy 1/R and variance at least (1-1/n)/4 by conditioning on the mixture. Every function has variance at most one quarter of its squared oscillation, which is at most R E/4. The ratio therefore lies between 1-1/n and one, with full support.

D/SharpRate supplies the law-uniform 8/R. E2 compares 4/R with the fixed-law ceiling, and its square grid has open boundaries.