# What can gravity tell us about the detector?

An exact exterior can hide a whole interval of different quantum states.
In one specified radiation model, knowing one additional energy scale
breaks that ambiguity. The conclusion depends on which physical inputs
we hold fixed. This is an inverse problem in a classical spacetime.

## First try to break recovery

Take two sources in geometric units. Assume that the excitation energy
left outside the pointer is radiated in a spherical pulse of known shape.
Hold the rest of each source fixed during its pulse.

| Mean energy or parameter | Source A | Source B |
|---|---:|---:|
| Nonradiating background | 2 | 1 |
| Input energy scale | 1 | 2 |
| Hidden mixture weight | 0 | 1 |
| Pointer gain | 0 | 1 |
| Initial gravitational mass | 3 | 3 |
| Radiated energy | 1 | 1 |
| Final gravitational mass | 2 | 2 |
| Initial squared rate ratio at radii 8 and 12 | 0.50 | 0.50 |
| Final squared rate ratio at radii 8 and 12 | 0.75 | 0.75 |

Every intermediate exterior mass is identical as well. Both the geometry
and the radiation source agree in the same exterior chart. At a fixed
mixture weight, choose the input scale to be two divided by two minus
that weight (divide by the whole difference). Subtract that scale from
three to obtain the background. This covers every weight from zero to
one with positive scales between one and two. The energy scale changes
between worlds. An independent measurement of the input systems could
therefore distinguish these worlds.

[Pulse.lean](Pulse.lean) proves in `history_iff` that the entire mass
curve for the chosen shape contains exactly the initial mass and the
total energy emitted. The theorems `invisible` and `uncalibrated`
show that even a decoder given the full noiseless history cannot
guarantee absolute error below one half without calibration. Guessing
one half attains this bound. It applies to observations determined by
that history alone, with no additional record of the interior.

## From the physics toward information

[Radiation.lean](Radiation.lean) implements the outgoing Vaidya exterior
with retarded time, areal radius, the cosine of polar angle and azimuth.
The chart excludes the origin and the angular poles. The metric is an
input. We check its inverse, torsion-free connection and metric
compatibility, then compute the Ricci and Einstein tensors using
coordinate derivatives. Components are independent of azimuth.

There is only one potentially nonzero covariant Einstein component,
the retarded-time pair. It equals minus twice the time derivative of
the mass divided by radius squared. A decreasing mass produces a
nonnegative contraction with every vector. The divergence of the
mixed source vanishes. The outward radial coordinate lines at fixed
retarded time are null and affinely parametrized. The proof checks the
coordinate identities and uses the usual coordinate definitions. It
does not construct a global manifold, a stellar interior or a matching
surface. Stress is expressed with the Einstein coupling absorbed.

The background solution is established physics. See
[P. C. Vaidya (1951)](https://doi.org/10.1007/BF03173260) and
[Betschart and Clarkson, section 5.2.1](https://arxiv.org/pdf/gr-qc/0404116#page=14)
for the outgoing metric and luminosity. The calculation here uses a
different angular coordinate from the independent component check.

## From information toward the physics

[Interaction](Interaction.lean) supplies the resonant energy-conserving
gate on two real two-level inputs with a ground-state pointer.
[Redistribution](Redistribution.lean) computes the compensating losses.
The pointer takes half the input scale times the hidden weight.
`gate_budget` derives the remaining mean energy from that same gate.

The additional physical assumption is that all remaining excitation
escapes as outgoing null radiation, while the pointer and background
stay behind. The model identifies those energies with contributions to
the exterior mass. There are no further binding, redshift, conversion,
transport or apparatus losses in this rule. The two-channel quantum
state is not itself a spherical radiation field. The conversion is
stipulated. No individual detection is equated with an expectation.

For a concrete pulse, the emitted fraction is the square of retarded
time times three minus twice retarded time, with the last difference
inside the product. It starts at zero and ends at one over the unit
interval. The derivative is nonnegative and vanishes at the endpoints.
Only that interval represents the pulse. The polynomial is not a
physical emission law for all real times. The `luminosity` theorem
connects the calculated curvature at any exterior radius to the gate's
remaining energy and the emission rate. `peak` gives a one-reading
inverse for a specified coordinate component at the known peak with
known input scale. This assumes calibrated access to that component.

## Which measurement breaks the ambiguity?

Two clocks are held at distinct, known radii beyond twice the initial
mass. Compare their infinitesimal proper-time rates against the same
retarded-time labels on outgoing rays. Use the inner squared rate
divided by the outer squared rate. The theorem `clock_pair` recovers
the mass from this ratio. It assumes the ray labels can be matched and
the clocks supported at fixed radii. It does not model a timing device.

- With the input scale known, take the ratio at the start and end.
  `two_epochs` recovers the hidden weight even with unknown background.
- With the background known, the initial mass supplies the scale.
  `same_background` proves uniqueness for positive scale.
- The independent readings required above are sufficient. With neither
  nuisance parameter fixed, at least one extra constraint distinguishing
  the family in the table is necessary. These two calibration choices
  are examples. Measuring only the same exterior more often cannot work.

For admissible nonnegative candidate masses, `resolution` bounds the
mass difference by the squared-rate ratio difference multiplied by the
product of the radii divided by twice their separation. If two candidates
fit one noisy ratio, use twice the ratio error as their difference bound.
This is a conservative bound on candidate separation. It deteriorates
for nearly coincident clocks.

After decoding masses, allow an arbitrary common additive offset and
bounded errors. [DualReading](DualReading.lean) gives the sharp
worst-case result for any finite schedule. With the start and end both
available and equal mass error bounds, the best guaranteed absolute
error in the hidden weight is the smaller of one half and four times
the mass error divided by the known input scale. For instance, a scale
of two and per-epoch mass error of 0.01 give an optimal radius of 0.02.
No finite number of intermediate readings improves that guarantee under
this error model. Independent random errors, a known absolute baseline
or raw ratio noise pose different problems.

## What would change the conclusion?

[Fixed-radius shell and calibration tests](INTERIOR.md) now give a
conditional surface source and show why the original unit-duration pulse
fails a pressure test for that source. The following describes the
starting problem for that calculation.

The first test of the physical assumption is an explicit interior and
junction model. Include the work of holding the apparatus, its mass
defect and the energy that reaches infinity. A hidden conversion
efficiency could imitate a different mixture weight. A measured
spectral line or independent input calibration could separate them.
Spherical null radiation is a different channel from the static
three-site potential in [the preceding study](REDISTRIBUTION.md).
There is no derivation of gravity from quantum information here and no
claim of priority.

Run `lake build Research Discovery`, then
`lake env lean -DwarningAsError=true research/Audit.lean` at repository
root. The optional [independent check](radiation_check.py) uses Python
and SymPy, recomputes the curvature and divergence in polar angle, and
checks exact examples without the Lean output.
