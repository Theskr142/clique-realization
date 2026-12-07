# Binary clique counts: exact edge interval and construction

Fix a clique size r ≥ 3. Suppose every prescribed count is zero or one. The number of ones must be rh for an integer h ≥ 0, since the r-cliques are disjoint and cover exactly those vertices. Write z for the number of zeros, and t(z,r−1) for the edge count of the balanced complete (r−1)-partite graph on z vertices.

The attainable edge counts are precisely the integers in the interval from **h binom(r,2)** to **h binom(r,2) + r(r−2) binom(h,2) + hz(r−2) + t(z,r−1)**. If the number of ones is not divisible by r, no graph exists.

**Upper bound.** A vertex outside one of the h designated cliques cannot have r−1 neighbors in that clique, or it creates another r-clique. This bounds the edges between cliques and from the clique vertices to the zeros. The induced graph on the zeros is K_r-free, so Turán's theorem bounds its edges.

**Construction.** Use the strong clique-partition construction of Erskine, Griggs and Širáň on the h core blocks, reversing the cyclic colors from their presentation: from an earlier block to a later block, join pairs whose color change modulo r lies in {1,…,r−2}. Adjacent core vertices always have distinct colors. A clique with all r colors must have its block indices nondecreasing around the color cycle: if the block of color c preceded the block of color c−1, their color change would be the forbidden value −1. Thus all block indices agree. These core blocks are exactly the r-cliques of the core. With z=0, this is their published extremizer.

Build the balanced complete (r−1)-partite graph on the zeros, with classes indexed by 0,…,r−2. Attach every member of class i to all core vertices of colors 0,…,r−2 except i. A clique using j≥1 zero vertices uses distinct zero classes, and its common core neighbors use only r−1−j colors. It therefore cannot have the r−j distinct core vertices required to make an r-clique. The construction attains the upper bound. Deleting edges that are not internal to the original block-cliques realizes every smaller allowed size. Iterating through all labeled vertex pairs gives an O(n²) algorithm.

**Credit and verification.** Grahame Erskine, Terry Griggs, and Jozef Širáň, [Clique-partitioned graphs, Lemma 2.1 and Theorem 2.2](https://arxiv.org/pdf/1809.00527#page=3), [published article](https://doi.org/10.1016/j.dam.2022.02.024), provide the core graph and zero-free formula. Priority for extending it to zero-count vertices is not established. The corollary has a written proof and reproducible tests but is not formally verified in Lean.

