# Certifying the physical endpoint

Import bounds from bounds.py and call bounds(row). The input is a dictionary with the CSV strings id, k, m, n, a, b and y0. The two outputs are fractions.Fraction objects, lower first. Parsing uses the written rational numbers throughout. A failed domain or width check raises ValueError. This module uses only the Python 3.10 standard library.

For the positive solution of y' = k*x^m*y^n, write s = 1+m and r = 1-n. Integration gives

    y(b)^r = y0^r + (k*r/s)*(b^s - a^s).

In the proposed panel k, s, r, a, b and y0 are positive. The right side as a function of the current x increases on the physical x interval. Its value at the initial endpoint is positive, and the code requires a positive lower bound for its value at the final endpoint. This proves positivity over the entire trip, including reverse travel, and justifies the unique positive r-th root.

For a positive rational x = A/B and reduced exponent p/q, the checker brackets x^(p/q) between j/M and (j+1)/M on a lattice with M = 10^90. Integer bisection locates j. An exact multiplication checks

    j^q * B^p <= M^q * A^p < (j+1)^q * B^p.

Equality on the left returns a singleton interval. Integer powers are evaluated as exact fractions. To bound b^s - a^s below, subtract the upper bound at a from the lower bound at b. Use the opposite bounds for the upper difference. Multiplication by the positive coefficient preserves order even on the reverse trip. Finally, raise the lower and upper primitive bounds separately to 1/r. The callable checks width strictly below 10^-75 before returning.

From this folder, run the synthetic controls with the lab's Python 3.10.21 interpreter.

    python -I -S -B bounds.py
    python -I -S -B bounds.py --plant

The first command must print ENDPOINT_CONTROLS_OK. The second deliberately substitutes seven for the known endpoint eight and must reject the bracket. The synthetic case uses both fractional clock and state powers. A reverse trip initialized at the true final state returns to one. A separate reversed trip leaves the positive domain and must be rejected.

After the case file is frozen, run

    python -I -S -B bounds.py --inputs ../Inputs.csv

The panel check verifies the 36 case identities, order and coefficients from Plan.md. On a finer grid of spacing 10^-105 it raises each returned endpoint back to r and verifies that the two sides enclose the integrated equation. Only an aggregate K_ENDPOINTS_OK receipt is printed. No output files, numerical step trajectories or measured optimizer outcomes are needed.
