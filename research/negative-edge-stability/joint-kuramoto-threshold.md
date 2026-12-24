SOURCE c9451b662e8ad1a7126dd67442b08a17a894aaebea7095f3fb4d453f6c541240
Kuramoto stability with two interacting negative edges

Two negative edges can each pass the one-edge resistance test while making a Kuramoto equilibrium unstable together. In the example below, the joint threshold is one half, while each individual threshold is two thirds.

**Lean theorem target.** For any finite connected undirected network with positive conductances and any finite list of oriented edges with nonnegative magnitudes, the signed Laplacian is positive semidefinite on mean-zero potentials if and only if the identity minus the weighted transfer-resistance matrix is positive semidefinite. Each matrix entry is the voltage drop across the row edge under a unit current from source to sink on the column edge, multiplied by the square roots of both magnitudes.

**Proof.** Use positive-network energy as the squared norm on mean-zero potentials. Send each potential to the vector of its oriented edge drops scaled by the square roots of the magnitudes. The signed energy is the positive energy less the squared Euclidean norm of that vector. Its nonnegativity is therefore equivalent to this map having operator norm at most one. A map and its adjoint have equal norm, since either norm is the supremum of their pairing over unit inputs and unit outputs. The adjoint sends each coordinate vector to the mean-zero potential produced by the corresponding scaled unit current. Thus the map composed with its adjoint is the weighted transfer-resistance matrix, proving the criterion.

**Negative test.** On a six-cycle, give each cycle edge coupling two and add chords from vertex zero to three and from one to four, each with coupling three fifths. Space the phases uniformly around the cycle. Cycle torques cancel and chord torques vanish, so this is an equilibrium. The Hessian conductances, given by coupling times cosine of the phase difference, are one on the cycle and negative three fifths on the chords.

Unit current from zero to three splits equally along the two length-three paths. The drop from zero to three is three halves, and the drop from one to four is one half. By rotation and reciprocity, the unweighted matrix has both diagonal entries three halves and both off-diagonal entries one half. Its largest eigenvalue is two. Each individual test gives nine tenths, while the joint test gives six fifths and detects instability.

This extends the D/Resistance to K/Stability link. Application to K/Frontier still requires bounding the joint matrix in its residual configurations.