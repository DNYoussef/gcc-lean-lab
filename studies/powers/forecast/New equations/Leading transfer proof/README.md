# When the pencil coefficients transfer

**Both coefficients in Steps by hand hold for positive nonunit starts,
fractional time powers and either travel direction.** They predict the
first nonzero asymptotic term. They do not prove that rounding the
estimated step count upward meets a finite tolerance or is cheapest.

This derivation uses the formulas in Home evidence/Pencil decisions/Steps
by hand/Reader.md and the parameter ranges in Unseen coefficients/Before
scores.md. It uses no nominations, numerical solves or outcomes.

## Remove the time factor

Consider y' = k x^m y^n on the trip from a to b, starting at y0. Assume
a, b and y0 are positive. Use p = m+1 and r = 1-n. Introduce signed drive

    s(x) = k (x^p - a^p)/p       for p nonzero
    s(x) = k log(x/a)            for p zero.

For nonzero k this is an affine change of the prescribed clock x^p or
log x. Every midpoint stage is identical after reparametrization since
the step and rate change by reciprocal factors. This is true also for
a negative p or reverse trip. The derivative ds/dx = k x^m gives
dy/ds = y^(1-r). Write

    S = s(b),   W0 = y0^r,   Z = S/W0,   A = 1 + r Z.

For r nonzero the exact path is W(s) = y(s)^r = W0 + r s. The endpoint
W1 = W0 A is positive exactly when A is positive. This guarantees the
entire affine segment is positive. For r zero, log y = log y0 + s and
we use W = W0 = W1 = A = 1. Zero drive needs no change to the state.
Neither zero powers nor sign-crossing inverse branches are used.

**Check for all specified U inputs.** On [1,3/2], m is between -3/2
and 1. Hence x^m <= 3/2 and |S| <= (2/5)(1/2)(3/2) = 3/10. For y0 = 7/8
and r <= 2 we have W0 >= (7/8)^2. For y0 = 9/8 and r >= -2 we have
W0 >= (8/9)^2, which is larger. Since |r| <= 9/5, even W0 - |r S| is
at least 49/64 - 27/50 = 361/1600. Thus every exact U path stays on
the positive branch. This is not a check of coarse numerical stages.

## Derive the local error in log state

Use equal steps h = S/N in drive. Take one step from physical state y,
set z = h/y^r and choose state power q, with q = 0 denoting natural log.
Write u for the normalized transformed increment divided by q when q
is nonzero. The actual midpoint formulas give

    u = z (1 + q z/2)^(1-r/q)           q nonzero
    u = z exp(-r z/2)                    q zero.

Indeed for power state the rate is q times (y^q)^(1-r/q), so the
midpoint value equals y^q times (1+q z/2). For log state the rate is
exp(-r log y), giving a midpoint log increment z/2.

Define B(t,v) = log(1+t v)/t when t is nonzero and B(0,v) = v. Then
B(q,u) is the numerical log increment. B(r,z) is its exact counterpart.
Their difference is the log of numerical state divided by exact state.
Expand around z = 0 using

    u = z + (q-r) z^2/2 - r(q-r) z^3/8
          + r(q-r)(q+r) z^4/48 + O(z^5)
    B(t,v) = v - t v^2/2 + t^2 v^3/3 - t^3 v^4/4 + O(v^5).

The degree one and two terms cancel. The cubic coefficient is

    -r(q-r)/8 - q(q-r)/2 + q^2/3 - r^2/3
      = (q-r)(5r-4q)/24 = C.

If q = r, the method is exact in real arithmetic, including q = r = 0.
At q = 5r/4 with r nonzero the cubic vanishes for a different reason.
The degree four coefficient is

    r(q-r)(q+r)/48 - q ((q-r)^2-r(q-r))/8
      + q^2(q-r)/2 - q^3/4 + r^3/4 = -r^3/512

where the last equality uses q = 5r/4. Exponentiating a log defect
starting at degree three leaves its leading coefficient unchanged.

## From one step to the endpoint

Fix the equation, positive branch, interval and chart, and let N grow.
For r nonzero let j = 3 and E = C in the ordinary case, or j = 4 and
E = -r^3/512 at the second cancellation. Here ordinary case means C
is nonzero, including log state if applicable. For input W the next
computed W is the exact update W+r h times the exponential of r times
the local log defect. Thus the actual numerical recurrence is

    Wnum_next = Wnum + r h + r E h^j Wnum^(1-j) + O(|h|^(j+1)).

Choose a closed buffer interval strictly inside the positive axis with
the entire exact segment in its interior. On it the local expansions
have uniform remainder bounds. For small enough |h| the predictor and
final power factors stay positive and all log expressions are defined.
Up to a first exit of Wnum from the buffer the error accumulates by at
most a constant times N |h|^j, because the exact update is translation.
That bound tends to zero and prevents any first exit for sufficiently
large N. Hence the uniform nodal error is O(|h|^(j-1)).

Replacing Wnum by the exact W in the leading sum costs O(|h|^(2j-2))
by bounded derivatives. Summed remainders cost O(|h|^j). The oriented
left sum h times the sum of W^(1-j) differs from its integral by O(|h|),
also for h negative. Decoding from W at the endpoint divides first-order
absolute W error by r W1 to give relative y error. The quadratic decoding
remainder is O(|h|^(2j-2)). Consequently the signed physical endpoint
error, numerical divided by exact minus one, is

    E h^(j-1) / W1 times integral from 0 to S of W^(1-j) ds
      + O(|h|^j).

For r = 0 use the log recurrence directly, without division by r.
Every step has the same log defect because z = h, so the total log
defect is N C h^3 + O(N |h|^4) when q is nonzero. Converting it to
relative error gives the same cubic-case formula with A = W0 = 1.

## Result and failure controls

The two oriented integrals of W^-2 and W^-3 are respectively

    S/(W0 W1),    S (W0+W1)/(2 W0^2 W1^2).

Substitution gives the two printed expressions, with N the step count.

    C nonzero:     C Z^3 / (A^2 N^2) + O(N^-3).
    q = 5r/4,
    r nonzero:    -r^3 Z^4 (1+A) / (1024 A^3 N^3) + O(N^-4).

The generic leading sign changes with direction at fixed initial state.
The second-cancellation leading sign does not, though its magnitude may
change because A depends on signed drive. The N^-3 expression shown is
only for that cancellation. Away from it one cannot obtain the next
global term just by retaining the local fourth coefficient.

For a falsifier use r = 1, q = 2, W0 = 2 and S = -1/4. The coefficient
of N^-2 is 1/3136. Replacing S by its magnitude gives -1/5184. Silently
replacing W0 by one gives 1/288. For r = -1, W0 = 1 and S = 1 the
solution instead blows up, so no finite relative endpoint claim applies.

Run python -I -B check.py. It multiplies truncated polynomials with exact
fractions. Through degree four their coefficients have degree at most
three in each exponent, so four distinct samples per variable suffice
to verify the identities by interpolation. The second-root substitution
is homogeneous of degree three at fourth order. Controls exercise the
log branches, orientation, nonunit normalization and blowup. The analytic
remainder and positivity argument is on paper. No floating-point solver
claim or uniform bound near a singularity is made.
