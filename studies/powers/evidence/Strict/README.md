# What must be known to certify a strict choice?

Fix a menu of valid settings, the work and size of each, and the selected
setting's error. Smaller is better. Every other setting must lose on at
least one of these three measures. The observation model allows any
nonnegative integer error for an unobserved alternative. It does not infer
one answer from another.

Only distinct alternatives using no more work and no more size can prevent
strictness. Call them rivals. Equality at either resource limit counts.

- **Yes.** Every rival must have been observed to have strictly larger
  error. This is sufficient, and every such observation is necessary.
  A missing rival could tie the chosen error, even when it is zero.
- **No.** One observed rival with equal or smaller error suffices and
  some such witness is necessary. Exact equality on all three measures
  defeats the test even if the choice is Pareto efficient.
- **Undecided.** With no witness against the choice and a missing rival,
  two completions agree on every observation and give opposite answers.
  Assign the missing errors the selected error to defeat strictness,
  or one more to establish it.

For a finite menu this means a positive verdict needs one observation per
rival, beyond the known selected value. A negative verdict can be certified
by one counterexample. Finding that counterexample may require inspecting
every rival. There is no requirement to look outside this region.

## What does one observation reveal?

StrictEvidence.lean covers exact values and a single comparison bit per
observed alternative. That bit asks whether its error exceeds the selected
error. It need not be the pass bit from a separate price study.

With equal work and size, let the chosen error be zero and another setting's
error be either zero or one. At tolerance one both settings always pass.
Strictness changes from false to true. Even learning every pass bit need
not decide a raw comparison. A valid miss with a measured error belongs in
the fixed menu. The theorem does not address unknown validity, uncertain
scores or inference from structure. The selected setting is included by
construction and its error is supplied separately, so any observation
record at that key is ignored.

## Lean map and check

The test theorem reduces the full comparison to rivals. observedBit and
filled connect both observation models to actual completions. securedIff
and refutedIff give the two exact certificates. undecided supplies opposite
completions. passBitsInsufficient proves the two-setting example.

Run python -B check.py with Lean 4.28.0 installed through elan, or give
an absolute compiler path as the sole argument. The runner uses only Std,
one compiler worker and a temporary directory. Receipt.txt lists the
seven named reports. Two negative controls change the boundary to accept
a tied rival or to require a strict error improvement for refutation.
Require exit zero and STRICT_EVIDENCE_OK 7 reports 2 controls.
