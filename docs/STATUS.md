# Mathematical scope and verified acceptance

The unconditional endpoint is
`SingleSpectrum.paper_main : SingleSpectrum.PaperMainStatement`.
The [module-system verification](../verification/runs/20261127T145415.431697Z-24344/report.json)
completed at `2026-11-27T14:59:25.192696+00:00`. It covers the library
endpoint and the independent Challenge's ordinary-limit formulation in
Solution. The [original acceptance report](../verification/runs/20261127T101746.308082Z-5/report.json)
preserves the earlier run before the port.

## The target and its meaning

`PaperMainStatement` states that for every natural number `r ≥ 3` there exist
real numbers `a < b` with

\[
[a,b]\subseteq\overline{\{\pi(F): F\text{ is one finite }r\text{-graph with an edge}\}}.
\]

The spectrum uses a single finite forbidden hypergraph. Its density is the
limit of the ordinary injective-copy extremal edge count divided by
`n.choose r`. The spectrum and its topological closure are distinct
definitions. No homomorphism or variational quantity has been substituted
for ordinary Turán density by definition.

`Construction/Main.lean` retains several parameterized assembly lemmas for
reuse. The final `paper_main` supplies the general density bridge, the
B upper bound, sparse-base existence and the C5 bound from internal
theorems. An intermediate theorem retaining one of these parameters is
not an outstanding mathematical assumption of the final endpoint.

## The exact C5 certificate

`Certificate/C5/CertifiedDensity.lean` proves

```lean
tightFiveCycle_turanDensity_le :
  tightFiveCycle.turanDensity ≤ (479 : ℝ) / 1000

tightFiveCycle_turanDensity_lt_twelve_twentyFive :
  tightFiveCycle.turanDensity < (12 : ℝ) / 25
```

The main argument needs only the strict second inequality. Its complete
certificate includes:

- Seven exact integer Gram factorizations with the required root
  symmetries, zero forbidden columns and repeated two-root columns.
- Actual finite-hypergraph encoding and decoding, and actual permutation
  semantics. The Mathlib permutation enumeration is connected to the
  verified witness-action table.
- All 1,024 five-vertex normalization records and all `34 × 1,024 = 34,816`
  six-vertex extension records. Each record supplies a concrete C5 map or
  an explicit permutation to a stored representative.
- All 835 representative inequalities, checked by exact arithmetic in
  Lean. The list is a verified cover; no assertion that it is a minimal
  or duplicate-free classification is needed.
- Nonnegative Gram-correction expectations under independent finite
  weighted sampling, including repeated sampled vertices. The exact edge
  expectation and the internal density–Lagrangian bridge produce the
  ordinary density bound.

The integer denominator is 6,000,000. For a C5-free six-vertex 3-graph `H`,
the pointwise inequality is

\[
216000000\,|E(H)|+\operatorname{codeScore}(H)\le2069280000.
\]

`codeScore` is the sum over all 720 permutations. There are 20 possible
triples, and `2069280000 / (216000000 * 20) = 479/1000`; no extra factor
of 720 is divided out. Computational accelerations are connected to this
score by proved equalities. Neither the Python preprocessing nor the
floating-point search is accepted as proof of any finite inequality.

## Unconditional sparse-base existence

`SparseBaseExistence` records the conclusion needed from Lemma 4.1: for all
sufficiently large orders, an actual triple system has maximum codegree
two, local sparsity on at most 96 vertices, the required medium-set
quadratic sparsity bound, and at least `5n²/16` edges.

`Construction/PartialSpreadExistence.lean` proves both

```lean
partialSpreadExistence : PartialSpreadExistence
sparseBaseExistence : SparseBaseExistence
```

with no mathematical premises. The construction runs actual triangle
removal for `floor(33N²/200)` steps. It proves common-neighbor drift,
rare-increment exponential moments, finite-history concentration and
deterministic first-exit tracking. For sufficiently large `N`, the
probability of completing this horizon is at least one half.

Conditioning the proved stopped-process spread bound on success produces
`PartialSpreadDistribution 200000000 N`. Every sample has codegree at
most one and at least `33N²/200 - 1` triples; the distribution satisfies
the required joint-inclusion bound. The zero-cardinality edge-set case is
handled separately, so conditioning does not wrongly absorb a factor of
two into a zeroth power.

Two independent samples and finite repair then yield the sparse base.
The `N²/64` budget covers the sum of overlap loss and actual deletion
loss. The argument also verifies local forbidden records, medium-set
sparsity and the remaining edge count. Success and quasirandom tracking
are proved, not assumed. The large constants provide slack; `N ≥ 10000`
alone is not asserted to suffice. Additional margin and exponential-tail
conditions are proved to hold eventually.

The older `sparseBaseExistence_of_spreadSTS` is a separate conditional
reduction from the explicit `SpreadSTSExistence` proposition. The final
main theorem uses the unconditional partial-system route instead. This
does not claim to prove the full Jain–Pham theorem.

## Other dependencies supplied internally

- **Density formula.** `Turan/DensityBridge.lean` proves the ordinary
  density equals the supremum of Lagrangians of finite homomorphism-free
  targets, using actual extremal graphs, finite sampling and limits.
- **B and J bounds.** `Turan/BFree.lean` and `Turan/JFree.lean` supply the
  needed ordinary density upper bounds through internal weighted proofs.
- **Sparse cones.** The sparse-cone `4/9` estimate requires both `Sparse`
  and `CodegreeLe 2`. It follows from compact optimization, stationarity
  and the explicit scalar inequality.
- **Cone membership.** Under the stated local-admissibility hypothesis,
  actual recovery homomorphisms and product exclusion give closure
  membership. Isolated vertices are explicitly handled.
- **Cone sequence.** Optimal-weight control and the deletion error give
  a cone Lagrangian sequence with an explicit cubic error. Its sparse
  bases are supplied by the unconditional construction above.
- **Five-part and interval argument.** Actual substitution, full-support
  component rigidity, product exclusion, the class supremum, fixed-point
  iteration, overlap and gap filling yield the three-uniform interval.
  The C5 parameter of the reusable closure lemma is supplied internally.
- **Higher uniformity.** Suspension, legal coloring, reinforced classes,
  product exclusion and their supremum yield the continuous strictly
  increasing transfer. The density bridge is supplied internally.

## Finite forbidden graphs and the range of the formalization

The finite-product criterion constructs an actual finite forbidden graph
for every sufficiently large approximation parameter. It proves ordinary
density bounds and takes their limit in the closed single-forbidden
spectrum. Thus every neighborhood of the relevant closure values contains
the density of a single finite graph with an edge. It does not assert that
each closure value itself is the density of one such graph.

The main chain applies the cone Lagrangian sequence directly to Proposition
6.4; the paper's Section 8 explicitly notes that the cone values in (4.11)
can be used this way. A separate named endpoint for the full quantitative
`π(Fₙ)` formulation of Theorem 1.4 has not been packaged. The main theorem
does not depend on that additional wrapper. Independent Hausdorff-dimension,
Lebesgue-measure and order-embedding corollaries are not asserted to have
been separately formalized merely because the main theorem is proved.

## Acceptance evidence

The figures below describe source commit
`a05bcf61c18bad22a9ee400edd223997929c64a9`. Verification of the migrated
modules and the independent Challenge is recorded by the
[commit-specific workflow](https://github.com/xliu2022/single-spectrum-lean/actions/workflows/verify.yml).

| Recorded quantity | Value |
| --- | --- |
| Project modules built | 312 |
| Project modules present in the axiom audit | 312 |
| All audited project declarations | 11,269 |
| Theorem declarations | 9,333 |
| Private declarations | 7,515 |
| Serial build-command duration sum | 361.481 seconds |
| Entire verification-run elapsed time | 373.831 seconds |

The theorem and private counts overlap. The complete audit is
[recorded here](../verification/runs/20261127T101746.308082Z-5/0317-all-axioms.log); the exact main-typecheck log is
[recorded here](../verification/runs/20261127T101746.308082Z-5/0318-main-theorem.log). All project modules are in the
aggregate import closure. The accepted source-file set and hashes are
recorded before and after the run. The only permitted transitive axioms
are `propext`, `Classical.choice` and `Quot.sound`; private and generated
decision declarations are included.

The serial module commands use `lake --fail-fast build +Module:olean`.
The final default-target command is `lake --rehash --fail-fast build`;
it retains aggregate rehashing before both audits and the unchanged-source
gate. Build duration sums these module commands and that single final
rehash command. Removing repeated per-module rehashing does not remove
the final aggregate hash check or any theorem-acceptance gate.

## References and trust

The supplied manuscript identifies the mathematical sources. Jain–Pham's
spread-system theorem, Füredi–Pikhurko–Simonovits' independent-neighborhood
result, Liu–Mubayi's sparse-cone result and the cited tight-five-cycle bound
are mathematical references, not trusted external Lean assumptions.
The necessary conclusions are supplied internally as described above.

The public `6/clank-lab` tight-five-cycle development at snapshot
`3e515aa926cc96f60982c39abe3789113cfc3f05` was inspected as a potential
reference. It is not imported, independently rebuilt or counted as a
discharged dependency in this project.

Acceptance applies to the recorded source snapshot. Reproducing it requires
the actual protocol in [VERIFICATION.md](VERIFICATION.md). A successful
preflight, a conditional theorem's clean axiom output or numerical
preprocessing alone cannot meet that protocol.
