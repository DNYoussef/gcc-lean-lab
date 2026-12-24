SOURCE 6d445b54493a8f8b4ed646280b471904613beda5dcfe573152137fbe6f514d49

The Unity defect as a sum of conditional mutual informations on a patch tree

**Lean theorem target in plain English.** Fix a finite family of linear probes on a finite-dimensional vector space over a field of size q, a finite indexed cover of the probes by patches, and one logarithm base greater than one. Every occurrence of an index uses the same probe. Let L consist of tuples in the product of the patch images that agree on repeated indices. Let G consist of tuples produced by a single latent vector. Write S for the shared-coordinate map on L. Under a uniform latent vector, let A_i denote patch i's reading, C all shared readings, and C_i the shared readings incident to patch i. Then the dimension of L modulo G times log q is the sum of three nonnegative quantities.

1. The dimension of S(L) modulo S(G) times log q.
2. The sum over patches of the conditional mutual information between A_i and C given C_i.
3. The sum of patch entropies given C minus the joint patch entropy given C.

**Proof.** A uniform latent vector gives uniform readings on every linear image. Upon conditioning on linear readings, the latent vectors form an affine fiber, so their images are again uniform. Each fiber of S on L is a product of local patch fibers over the specified incident readings. Its log size is the sum of patch entropies given C_i, since each local fiber has constant size. The log size of a fiber on G is the joint patch entropy given C. Taking the log size ratio of L and G gives term 1 plus the difference of these fiber entropies. Add and subtract the sum of patch entropies given C. Since C_i is determined by both A_i and C, the resulting per-patch differences are term 2. They are nonnegative by containment of conditional supports. Term 3 is nonnegative because the joint conditional support lies in the product of its marginal supports.

**New deduction and Lean target.** Assume additionally that the patches admit a rooted tree in which the patches containing each probe form a connected subtree. In any parent-before-child order, the defect times log q equals the sum, over nonroot patches, of their conditional mutual information with the joint earlier readings given their readings shared with their parent.

Indeed, every index shared with an earlier patch occurs in the parent, by the tree path. Each compatible prefix therefore extends by exactly one local fiber's worth of readings. That fiber is nonempty because the parent reading is locally realized. For globally realized prefixes, the extension count instead has log equal to the patch entropy given all earlier readings. Taking the ratio of successive extension counts and multiplying over the order gives the claim. The root counts cancel.

**Negative test in bits.** Over the binary field, use patches reading the pairs x,y and y,z and z,x, with z equal to x plus y. Each pair has full image. L has eight elements and G has four. Terms 2 and 3 vanish, so omitting term 1 misses one bit. The three shared indices require all three pairwise tree edges.

The cover formulation uses the setting of U/LinearCover and U/LinearLoss. Two patches give one conditional mutual information, as in Astra's Result D. For the diagram edge probes specifically, U/UnifiedSystem.measurement and U/Protocol identify it with the log minimum deterministic alphabet.
