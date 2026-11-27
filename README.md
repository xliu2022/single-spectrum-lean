# Single-hypergraph Turán spectrum: Lean formalization

**Source:** Wanfang Chen and Xizhi Liu, *Intervals in the closure of the single-hypergraph Turán spectrum*, supplied manuscript `Turan-spectrum-v61.pdf`.

## Palomar statement and proof

[Challenge.lean](Challenge.lean) states Theorem 1.1 using finite sets of
edges, an injective map on all vertices, and the limit of normalized
extremal numbers. For each uniformity at least three, the closure of the
resulting set of densities contains a nondegenerate closed interval.
[Solution.lean](Solution.lean) identifies the two definitions of the
extremal number and applies the library's convergence and interval theorems.
The single theorem selected in [comparator.json](comparator.json) is
`SingleSpectrum.interval_in_closure_of_single_turan_densities`.

[formalization.yaml](formalization.yaml) records the source, authorship,
GPT assistance, review status and scope. Each push to `main` runs the
[Linux verification workflow](https://github.com/xliu2022/single-spectrum-lean/actions/workflows/verify.yml).
The workflow builds the independent modules, audits the proof declarations,
and runs Comparator with Lean and NanoDa. The run for a given commit supplies
that revision's verification results.

The [Palomar mechanical preflight](https://github.com/xliu2022/single-spectrum-lean/actions/workflows/palomar.yml)
can also be run manually on a selected revision. It invokes the registry's
pinned verifier with the standard runner profile and publishes its mechanical
report as a GitHub Actions artifact.

The [module-system verification report](verification/runs/20261127T145415.431697Z-24344/report.json)
records all 319 commands succeeding against proof source
[`868ea45`](https://github.com/xliu2022/single-spectrum-lean/commit/868ea45fb5906315a676530189003d37927e21fb).
The [axiom audit](verification/runs/20261127T145415.431697Z-24344/0318-all-axioms.log)
covers 11,338 declarations in 313 proof modules, including 7,342 private
declarations. The [main-theorem check](verification/runs/20261127T145415.431697Z-24344/0319-main-theorem.log)
records the three permitted axioms for both the library theorem and the
Solution theorem.

## Verified main theorem

The development proves the paper's main theorem as
`SingleSpectrum.paper_main : SingleSpectrum.PaperMainStatement`.
For every integer `r ≥ 3`, a nondegenerate closed real interval lies in the
topological closure of the ordinary Turán densities of individual finite
forbidden `r`-graphs having at least one edge.

The endpoint is unconditional. The general density–Lagrangian formula,
the auxiliary B bound, sparse-base existence and the sufficient C5 upper
bound are supplied by internal proofs. The last of these is established
by an exact finite certificate for `π(C₅³) ≤ 479/1000 < 12/25`.

The final entry in [Construction/Main.lean](SingleSpectrum/Construction/Main.lean) is:

```lean
theorem paper_main : PaperMainStatement :=
  paper_main_of_cycle_bound
    tightFiveCycle_turanDensity_lt_twelve_twentyFive
```

The retained `paper_main_of_…` lemmas expose reusable mathematical
interfaces; their parameters are all supplied in `paper_main`.

## Verification of the original source snapshot

The archived [verification report](verification/runs/20261127T101746.308082Z-5/report.json)
records `verification_passed=true` and `main_theorem_proved=true` for the
unchanged source snapshot checked in that run, preserved at commit
[`a05bcf6`](https://github.com/xliu2022/single-spectrum-lean/commit/a05bcf61c18bad22a9ee400edd223997929c64a9).
This record predates the module-system migration and the independent Challenge.

| Item | Recorded result |
| --- | --- |
| Run | `20261127T101746.308082Z-5` |
| Completion time, UTC | `2026-11-27T10:24:00.139055+00:00` |
| Project modules built | 312 |
| Project declarations audited | 11,269 |
| Of these: theorem declarations | 9,333 |
| Of these: private declarations | 7,515 |
| Sum of serial Lake build-command durations | 361.481 seconds |
| Entire verification-run elapsed time | 373.831 seconds |

The theorem and private-declaration counts overlap; they are not a
partition of all declarations. The audit includes generated decision
auxiliaries and checks transitive axiom dependencies. See
[STATUS.md](docs/STATUS.md), [the Chinese proof guide](docs/PROOF_GUIDE.md)
and [the acceptance protocol](docs/VERIFICATION.md) for the mathematical
scope and exact evidence.

## Mathematical components

| Part | Proved mathematical content |
| --- | --- |
| Hypergraph foundations | Actual uniform finite edge sets, edge-preserving homomorphisms, non-induced embeddings, restrictions, relabeling, products, cones and suspensions. |
| Lagrangians | Factorial normalization, compact maximization, optimal positive supports, stationarity, two-coverage, homomorphism monotonicity, and exact finite weighted sampling. |
| Ordinary Turán density | Actual injective-copy extremal numbers, averaging monotonicity, convergence, and separate definitions of the single-forbidden spectrum and its closure. |
| Lemma 2.1 | Equality between ordinary Turán density and the supremum of Lagrangians of finite homomorphism-free targets, proved using finite complete-box inequalities, collision bounds and two limits. |
| Product method | The finite-product criterion, Greenwell–Lovász coloring classification, support restrictions and homomorphism-closed classes. |
| Section 3 | Cone membership, including apex-fiber rigidity, majority recovery, restoration and product exclusion. The needed J and B bounds are internal. |
| Section 4 | Unconditional sparse-base existence through actual triangle removal, finite concentration and repair; sparse-cone bounds, optimal-weight estimates and a cubic-error cone sequence. |
| Sections 5–6 | Five-part construction, its supremum and product exclusion, preservation of the spectrum closure, fixed points, sequence spacing, iteration, overlap and gap filling. |
| Section 7 | Suspension removal, color counting, column recoloring, reinforced constructions, their supremum and product exclusion, and continuous strictly increasing uniformity transfer. |
| C5 certificate | Seven exact integer Gram blocks, finite graph encoding and permutation semantics, exhaustive coverage, all 835 representative inequalities, and the weighted-sampling passage to ordinary density. |

The sparse construction uses a proved constant-density triangle-removal
process to produce spread partial triple systems. It does not assume
Jain–Pham's spread Steiner-system existence theorem. The older conditional
STS reduction remains available as a separate interface.

## Scope

The result concerns the **closure** of the single-forbidden spectrum; it
does not assert that this countable spectrum itself contains an interval.
The finite-product criterion constructs actual finite forbidden graphs
approximating the required values. It does not claim that every value
obtained in the closure equals the density of a single graph.

The main chain uses the cone Lagrangian sequence directly in Proposition
6.4, as also noted in the paper's Section 8. A separate named endpoint for
the complete quantitative `π(Fₙ)` sequence of Theorem 1.4 has not been
packaged. Nor does this main-theorem formalization claim every independent
dimension, measure or order-theoretic corollary in the paper.

## Reproduction

The versions are pinned:

- Lean: `leanprover/lean4:v4.35.0-rc2`
- Mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`

With the pinned toolchain available through `elan`:

```sh
lake exe cache get
LEAN_NUM_THREADS=1 python3 scripts/verify.py
```

On Linux with Bubblewrap installed, run the same comparison as the workflow:

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

The verifier builds every project module serially with
`lake --fail-fast build +Module:olean`. It then runs the genuine default
build as `lake --rehash --fail-fast build`, rehashing the aggregate once
before it audits all project-owned declarations and checks the exact
`example : PaperMainStatement := paper_main`. Source hashes must remain
unchanged during the run. A preflight-only check always leaves both
completion flags false. See [VERIFICATION.md](docs/VERIFICATION.md).

The source archive excludes compiled objects and local dependency symlinks.
`lake-manifest.json` records dependency revisions. Checking the fixed
integer C5 certificate does not require a numerical optimizer.

## Trust policy

Every accepted theorem has a Lean proof term. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. The complete audit
includes private and generated declarations and rejects `sorryAx`, custom
axioms and compiler-dependent native-decision axioms. The only `sorry` is
the deliberate statement hole in the independent Challenge. All Solution
proofs are provided by the proof development.

The numerical C5 search proposed integer data. Its floating-point output
is outside the proof boundary. Exact Gram identities, graph semantics,
coverage, inequalities and the sampling argument are checked in Lean;
the final acceptance also checks the unconditional endpoint and all
project declaration dependencies.

## License

Apache 2.0; see `LICENSE`.
