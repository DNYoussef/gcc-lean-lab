# Which settings survive all 128 step counts?

A price winner and a frontier member answer different questions. At a
fixed price, a passing setting may beat every cheaper alternative. On the
raw frontier, a more expensive setting can still earn its place by reducing
error. This check compares all 96 related V trips, 100 time and state chart
pairs and integer counts from 1 through 128. The 1,228,800 settings belong
to one family. The finite frontier does not describe larger counts.

The input data and kernels are the ones preserved in Lean Lab commit
bff9a94d8ff97e55d7d8d82d084dd7f7896edf65. This check supplements the
positive-count price results in the [clock study](../clocks/README.md).
It makes no claim about a population or the quality of an optimizer.

## Rebuild the finite menu

Keep this folder beside clocks and forecast under studies/powers.
Use CPython 3.10.21 and its standard library. See the
[reference Windows build](../README.md#reference-python-build).
From this folder run these commands.

    python -I -S -B verify.py --check
    python -I -S -B verify.py

The first checks the [pins](Pins.sha256), loads the committed modules
and exercises failure controls. Expect GRID_INPUTS_OK. The second repeats
those checks, solves every setting in both implementations on one worker,
and requires GRID_REBUILD_OK 1228800 pairs. Allow several minutes. In a
detached copy add --powers followed by the path to studies/powers.

No saved endpoints, trial rows, optimizer traces, third-party packages,
network service or Git command are needed. The runner keeps one trip at
a time. It hashes CSV rows in memory and writes no output files. A different
math library can change the final binary64 digits and fail the byte check.

## What the hashes cover

Common.csv is the SHA-256 comparison for a virtual CSV. Its header is the
first 14 columns of the recorded V ledger. Each row contains the trip,
zero-based index, chart, step count, invalid flag, both endpoint values,
both modeled work counts, both slope-call counts, both sizes and the joint
one-ppm pass flag. The last column of the original ledger recorded which
earlier computation supplied a row. It is excluded. Rebuilding the full
menu cannot reconstruct that history. The reference digest came from
removing that field from the original header and each row, preserving the
other ASCII fields in order with LF endings.

The literal and autonomous-package implementations use their own work
and size scores. Accuracy uses the worse of the two physical relative
errors. The runner compares the exact binary64 values with the 130-digit
reference. It checks the error order, worst endpoint, side and pass boundary
against both ends of the saved independent physical enclosure.

Cases.csv and Frontiers.csv must match their entire recorded files,
including row order, ties, displayed raw errors and membership. A setting
survives when no rival improves one objective without worsening another.
Equal triples all survive together if undominated. Only a unique surviving
triple makes every different valid choice lose on some objective. Flooring
gives every passing setting identical accuracy credit. It leaves valid
settings that miss the tolerance in the competition.

Across all trips, both implementations reached one ppm on 734,830 settings.
Every setting produced two positive finite endpoints.

| Bill | Raw frontier settings | With one-ppm floor | Tied settings after flooring |
| --- | ---: | ---: | ---: |
| Literal | 49,414 | 6,893 | 10 |
| Autonomous package | 25,465 | 1,465 | 0 |

## Check a separate archive without solving again

For an existing copy of the full V frontier tables, supply its directory.

    python -I -S -B verify.py --archive "PATH_TO_FULL_V_FRONTIER"

This mode requires the pinned Cells.csv.gz, Cases.csv and Frontiers.csv
in that directory. It checks their bytes, recomputes scores and frontiers
from the archived endpoint pairs and compares the same three CSV digests.
Expect GRID_ARCHIVE_OK 1228800 pairs. This mode performs no equation
solves. Neither mode replays search visits, optimizer returns or the split
between reused and newly incurred work.
