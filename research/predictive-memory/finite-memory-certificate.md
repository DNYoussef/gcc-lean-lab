SOURCE 5e2d2eab877121a0655ff7ba409af04a00b0c0a21f58d6dc10fe2a3637da05aa
A finite certificate for predictive memory and persistence

A process with a minimal realization of dimension d either has predictive memory at most d choose two or has no finite predictive memory. A descending sequence of subspaces certifies which case holds and is invariant under invertible hidden-state coordinate changes.

Work in the reachable, observable row space. After a common suffix, a history with zero resulting mass has zero mass for every continuation, so its resulting row is zero by observability. For two histories with positive resulting mass, their future distributions agree exactly when their resulting rows are proportional. The history rows span the realization, so their pairwise exterior products span its second exterior power. Thus a suffix erases every predictive distinction exactly when its induced exterior map is zero.

Start at stage zero with the entire second exterior power. At each step take the sum of the images of the current subspace under the induced letter maps. Induction identifies stage k with the sum of the images of all length-k exterior products. The first step gives a subspace of stage zero, and the update preserves inclusion, so the stages descend. Equality at consecutive stages forces equality thereafter. The first zero stage therefore gives the least sufficient memory length. If no zero occurs by d choose two, some step has repeated a nonzero subspace, which certifies persistence. A coordinate change carries every stage to its counterpart by the induced exterior map.

**Exact Lean theorem target.** For any finite family of endomorphisms of a d-dimensional real vector space, some natural-number length makes every product of that length on the second exterior power zero if and only if length d choose two does.

**Negative test.** Start in state 1. Letter A sends 1 to 2 with weight one and 2 to 3 with weight one half. Letter B sends 2 to 1 with weight one half and 3 to 2 with weight one. Omitted weights are zero. All states are reachable, and the masses of the empty word, A, and AA give three independent measurements. Both AA and BB have rank one, yet AB acts by multiplication by one half on the span of states 1 and 2. Testing powers of individual letters therefore misses persistent distinctions.

This gives the finite stopping rule for Astra's exterior-square proposal on the SH/Histories realization, linking OB/ShortWords to the predictive-memory question in Q/Memory and OB/Window.