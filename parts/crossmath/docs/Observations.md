# Observations (CrossMath investigations)

Part of the CrossMath part of gcc-lean-lab (Lean 4.28.0, Mathlib v4.28.0). Build and audit
commands, and the measured counts, are in [../README.md](../README.md). The `Observations`
modules import the GrossmanKatz and Synergetics parts and some `CrossMath` modules of this
repository. The interactive explorer, the Python experiments and their recorded outputs from the
original release are not in this repository.

## Read the main theorems

```lean
import Observations
open Observations

#check Brace.rank
#check Brace.same_weights
#check Weak.no_uniform
#check Spectrum.eigen
#check Spectrum.reconstruct
#check Balance.agreement
#check Joint.rigid_iff
#check Joint.prescribe
#check Joint.common_tangent
#check Joint.comparison
#check Joint.threshold
```

| Question | Files under `Observations/` |
|---|---|
| What does rank alone count? | `Brace.lean` |
| Can all brace readings approach zero with a nonvanishing reference? | `Weak.lean` |
| Which directions weaken? | `Directions.lean`, `Certificate0.lean` through `Certificate5.lean`, `Spectrum.lean` |
| How do shell count, geometry and cost compete? | `Asymptotic.lean`, `Balance.lean` |
| What if only one joint moves? | `Joint.lean`, `ContactOrder.lean`, `OrderLimit.lean` |
| Can the 24 starting bars move continuously? | `Motion.lean` |
| What survives vertex deletions and measurement error? | `Contacts.lean`, `Noise.lean` |
| Can five data points rule out positive mixtures? | `Moments.lean`, `Phase.lean` |
| At the exact error threshold, how many sequences still fit? | `MomentUniqueness.lean` (one, in both examples; a worked case of known moment theory) |
| What is lost when positive channels are pooled? | `Flux.lean` |

`../Audit.lean` rejects project axioms, unsafe public declarations and unexpected transitive axioms. The three standard axioms allowed by this check are `propext`, `Classical.choice` and `Quot.sound`. The audit covers imported project modules, including safe generated declarations. Neither the experimental Python nor browser JavaScript is trusted by a Lean proof.
