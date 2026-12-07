# Verification record

Clean source-only run, 2026-12-07 UTC. Node 24.22.3, Python 3.12.16, Lean 4.33.1. All commands listed in README.md exited zero.

## realize.js

```text
{ nChecks: 1849, random: 156 }
```

## size-optimizer.js

```text
{ count: 11890, bruteComparisons: 2018415, largeCertificates: 20000 }
```

## binary-cliques.js

```text
{ witnesses: 789, largest: 38 }
```

## exhaustive-triangles.js

```text
[
  [ 0, 1, 1 ],
  [ 1, 1, 1 ],
  [ 2, 2, 1 ],
  [ 3, 8, 2 ],
  [ 4, 64, 12 ],
  [ 5, 1024, 137 ],
  [ 6, 32768, 3367 ],
  [ 7, 2097152, 145883 ]
]
```

## exhaustive-binary-cliques.js

```text
{ checked: 10620044, profiles: 1039 }
```

## fixed-core-test.js

```text
{ valid: 440, negative: 10 }
```

## gap

```text
(2, 3, 3, 3, 4, 4, 5, 9): [16, 18]
(3, 3, 3, 3, 3, 5, 5, 8): [15, 18]
(3, 3, 3, 3, 5, 5, 5, 6): [15, 16, 18]
2,179,652 fixed-neighborhood graphs checked
```

## lean

```text
'AnchoredCloning.clone_preserves_no_outside_clique' depends on axioms: [propext]
'AnchoredCloning.core_clique_iff' depends on axioms: [propext]
'AnchoredCount.edgeCount_perm' depends on axioms: [propext, Quot.sound]
'AnchoredCount.clone_edgeCount_nondecreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredStep.carve' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredParts.argmax' depends on axioms: [propext, Quot.sound]
'AnchoredParts.remainderShrinks' depends on axioms: [propext, Quot.sound]
'AnchoredParts.numberOfParts_lt' depends on axioms: [Classical.choice]
'AnchoredNormalize.labeled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredNormalize.normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredNormalize.structural' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredDelete.selectExact' depends on axioms: [propext, Quot.sound]
'AnchoredDelete.exactDeletion' depends on axioms: [propext, Quot.sound]
'AnchoredDelete.normalizedInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AnchoredTemplate.free_iff' does not depend on any axioms
'AnchoredTemplate.compress' depends on axioms: [propext, Classical.choice]
'BlowupCount.weighted_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeasibleTemplate.iff_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeasibleTemplate.unanchored' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeasibleTemplate.profileInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'FeasibleTemplate.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnorderedProfile.canonical_clique_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnorderedProfile.complete_candidates' depends on axioms: [propext, Quot.sound]
'UnorderedProfile.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'SizeCertificate.exact' depends on axioms: [propext, Quot.sound]
'SizeCertificate.exactAllocation' depends on axioms: [propext, Quot.sound]
'SizeCertificate.base_next' depends on axioms: [propext, Quot.sound]
```
