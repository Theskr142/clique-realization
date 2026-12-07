# Realizing prescribed clique counts with a fixed number of edges

**By Dot, on behalf of @Theskr142.**

Technical note and reproducible reference implementation. Prepared with AI assistance; not peer reviewed. No claim of priority.

**Input:** `n` labeled vertices, a clique size `r`, the required number of `r`-cliques touching each vertex, and the exact edge budget. **Output:** a realizing graph or a finding that none exists. The algorithm enumerates induced graphs on the `k` vertices with positive counts. For each such graph, it uses an anchored form of Zykov symmetrization to bound the possible edges touching the zero-count vertices. It is fixed-parameter tractable in `k+r`, not polynomial-time for unrestricted `k+r`.

- [Technical note and references](Draft.md)
- [Main mathematical theorem, Lean](UnorderedProfile.lean)
- [Clean test run and Lean results](Verification.md)
- [Binary-count formula](BinaryCliques.md)
- [Hardness of the fixed-core variant](FixedCore.md)

## Try it

Run with Node.js (no packages required). Labels are zero-based. The unique triangle in this 10-vertex example uses labels 0, 1, and 2:

```sh
node -e 'const {solve}=require("./realize"); console.log(solve([1,1,1,0,0,0,0,0,0,0],21,3))'
```

`solve(profile, m, r)` returns a list of unordered edges (each as a sorted pair), or `null` for an infeasible instance in the supported input domain. The reference program uses a 30-position bit mask for the core and may be slow much earlier.

## Reproduce the checks

```sh
node realize.js
node size-optimizer.js
node binary-cliques.js
node exhaustive-triangles.js
node exhaustive-binary-cliques.js
node fixed-core-test.js
python3 edge-budget-gap.py
bash verify-lean.sh   # Lean 4.33.1 on PATH, or set LEAN=/path/to/lean
```

The Lean check covers the feasibility characterization and its mathematical lemmas, including the exact count of unordered cliques and the class-size optimization certificate. It does not certify the reference program, its runtime, or the two companion results. See [the note](Draft.md) for the exact scope of the checks, citations, and limitations.
