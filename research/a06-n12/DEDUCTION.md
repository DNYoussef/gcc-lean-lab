SOURCE 1267898b274e94fd734f2a646d19b5e8fbd04fcd68c146ed3ce0a518c7fea532
An exact second-order criterion for a single attachment

**Lean theorem target**

Let a finite bar framework in real three-space have an affinely spanning, infinitesimally rigid remainder and one added site joined only to a nonempty set of anchors in that remainder. The framework is second-order rigid if and only if the site lies in the affine hull of its anchors or the attachment bar directions span three-space.

**Proof**

Given a second-order flex, compose its motion through second order with a time-dependent rigid motion that cancels the remainder's velocity. Both differentiated length constraints are preserved. With zero remainder velocities, the second-order equations on the remainder reduce to the infinitesimal rigidity equations for its accelerations. Subtract this rigid acceleration field everywhere. The anchors now have zero velocity and acceleration.

At the added site, the velocity is perpendicular to every attachment bar direction. The dot product of its acceleration with each bar vector pointing from anchor to site equals minus its squared speed. Subtracting two such equations makes the acceleration perpendicular to every difference of anchors.

If the site lies in the anchor affine hull, the bar vectors lie in the span of anchor differences. The dot products therefore vanish, forcing zero speed. If the bars span three-space, the velocity already vanishes by perpendicularity.

Otherwise, choose any nonzero velocity perpendicular to all bars. The perpendicular displacement from the anchor affine hull to the site is nonzero, and its dot product with each bar vector equals its own squared length. Scale that displacement to give the required acceleration. This flex is nontrivial because a rigid velocity field vanishing on an affinely spanning remainder vanishes everywhere.

**Negative test**

Place three anchors at minus one, zero, and one on the x-axis. Add two points off that line to make an affinely spanning complete remainder. It is infinitesimally rigid: the six edges of a spanning tetrahedron force its affine velocity field to have skew linear part, and distances to the four tetrahedron vertices fix the fifth velocity after subtracting that field. Put the added site one unit up the y-axis. It can rotate about the x-axis while preserving all three lengths. Coplanarity and rank two alone therefore fail.

**Exceptional deletions**

Three noncollinear anchors coplanar with the site satisfy the criterion. NB section 3 supplies the 24 cases, and U/LocalStress `second_iff` and U/Acceleration are the indicated formal links. The excerpts lack the casewise geometry and remainder rigidity evidence, so the 24 applications remain conditional. Prestress stability and global universal rigidity are separate claims.