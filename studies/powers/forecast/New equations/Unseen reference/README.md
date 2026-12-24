# Independent physical reference for 192 coefficient cases

All 192 input intervals stay on the finite positive branch. The smallest certified lower bound on the separated state throughout any interval exceeds 0.336, on U190. Each final physical state is enclosed between the two exact decimal rationals in [Reference.csv](Reference.csv). The widest enclosure spans five units in the 145th decimal place.

[oracle.py](oracle.py) reads the frozen rational inputs directly. With p=m+1 and r=1-n the original equation gives

    y(x)^r = y(a)^r + (r k/p) (x^p-a^p).

The derivative of the right-hand side has fixed sign for positive time. Its minimum on the full interval is at one end, including backward solves. A certified positive lower bound at each end permits the positive real power 1/r throughout. To evaluate a rational power with denominator q, the program brackets its scaled positive qth root by checking adjacent integer qth powers against the exact numerator and denominator. Negative exponents invert the positive input. Every interval operation respects sign and monotonicity. The endpoint enclosure uses the original input fractions, including coefficients that binary64 rounds.

[check_trials.py](check_trials.py) tests binary64 hexadecimal endpoint values without executing a solver. From each target enclosure it derives an inclusive lower and upper passing float for the physical one-part-per-million test. It proves by exact rational comparison against the adjacent floats that no binary64 result can have ambiguous status at either threshold. Each stored joint pass requires a finite positive estimate within those bounds from both kernels. An empty field records a solver-reported invalid estimate and counts as failing; this check cannot establish the reason the solver emitted an empty field. It checks every supplied row and looks for every precommitted candidate key. It does not certify the solver's arithmetic, cost model, or search stopping rule.

Run from this directory with the frozen sibling directory `Unseen coefficients`:

    python -I -B oracle.py
    python -I -B check_trials.py

The oracle uses the Python standard library. Its controls include an exact forward and reverse solution, a crossed pole, a negative fractional power and a strict test for ambiguous or out-of-band reference values. Trial controls check both nearest failing neighbors and deliberately mark an invalid pair as passing. The verifier binds the original input and prediction files by their SHA256 hashes and reports the SHA256 of the trial file it actually assessed.

## Frozen trial result

All 105,341 emitted trial labels across 192 tasks match the exact reference test. Both implementations pass 698 rows and fail 104,643 rows. They agree on the pass criterion on every row. Each implementation emitted 23 empty estimates. All 352 distinct precommitted candidate keys occur in the checked file. The [receipt](Evidence.txt) includes the trial hash.
