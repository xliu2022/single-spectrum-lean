# Exact six-vertex C5 certificate

This directory preserves the human-readable integer input used to generate the
Lean certificate modules. The JSON file is not a trusted theorem oracle.
The authoritative assertions are the Lean declarations and their kernel checks.
The complete certificate and its ordinary-density consequence passed the
real project build and declaration audit in run `20261127T101746.308082Z-5`,
completed at `2026-11-27T10:24:00.139055+00:00`. See the
[archived report](../../verification/runs/20261127T101746.308082Z-5/report.json)
and [mathematical status](../../docs/STATUS.md).

## Normalization

There are seven positive semidefinite blocks, with root sizes 0, 2 and 4.
The five four-root types have masks 0, 1, 3, 7 and 15. Triple masks use
lexicographic order on the unordered triples of the labelled vertex set.
The integer matrices have common denominator 6,000,000. The unsymmetrized
integer Gram factors have 1, 6, 31, 35, 32, 22 and 10 rows, respectively.

For a six-vertex 3-graph, the symmetrized integer score sums the local
score over all 720 vertex permutations. For every C5-free such graph, the
certified finite inequality is

    216000000 * number_of_edges + score <= 2069280000.

The right side equals `216000000 * 20 * 479 / 1000`. Positive semidefiniteness
makes the expected score nonnegative under independent weighted samples.
Thus this normalization gives the density cutoff 479/1000, strictly less
than 12/25. The reusable sampling-to-density lemmas retain the pointwise
six-vertex bound as an explicit premise. The final
[CertifiedDensity.lean](../../SingleSpectrum/Certificate/C5/CertifiedDensity.lean)
supplies that premise from all 835 representative inequalities and the
complete finite-coverage proof. Its `finite_six_vertex_bound` applies to
actual C5-free six-vertex hypergraphs; the resulting ordinary-density
endpoints are `tightFiveCycle_turanDensity_le` and
`tightFiveCycle_turanDensity_lt_twelve_twentyFive`. The latter is supplied
to the unconditional `paper_main` in `Construction/Main.lean`.

## Data and trust

`gram_factors` contains the integer factors before root symmetrization;
`blocks` gives the flag lists, root types and matrix-entry indices; `qvars`
contains the integer matrix entries. `representatives` gives 835 masks.
`counts` records the untrusted search program's feature counts, retained
for inspection. The Lean finite inequalities compute the actual score,
not these stored feature counts.

The `scale` and `cutoff` fields record how a numerical candidate was rounded.
They have no role in the mathematical trust of the final certificate.
Every Gram identity, finite inequality, case reduction and forbidden-cycle
witness is proved in Lean. `decide +kernel` performs kernel reduction;
no native-evaluation axiom is used.

The Lean source uses balanced lookup trees for matrix rows and fixed-width
natural-number digits for some finite witness tables. The lookup functions
are explicitly defined using comparisons, division and remainder. Pure data
modules are compiled separately from the Mathlib proof layer to keep memory
usage manageable. The exact identities are checked on the decoded values
themselves, so correctness does not depend on trusting a generator.

## Coverage and score computation

The finite cover checks all 1,024 five-vertex root codes and all 34 sets of
1,024 extensions. Each six-vertex reduction record provides either an
actual C5 map or a concrete permutation to a representative. The 835 masks
need only form a verified cover; they need not be a minimal, duplicate-free
or exact isomorphism classification. All representatives satisfy the
pointwise finite inequality above.

The original sum over 720 permutations is preserved by proved score
equalities. In particular, `TwoRootGrouping` and `TwoRootKernel` justify a
`45 × 16` partition of the two-root contributions: there are 45 canonical
role tuples, each with multiplicity 16. The theorem
`SingleSpectrum.C5Certificate.codeScore_eq_grouped` in `GroupedScore.lean`
holds for every twenty-bit graph code. The zero-root and four-root contributions retain
the 720-row sum. This grouping is an equality-based computation shortcut,
not a change in the certificate or a new numerical assumption.

Arithmetic bit selection and the actual permutation-enumeration bridge
are likewise connected to their original definitions by Lean equalities.
The kernel checks the finite inequalities on these proved-equivalent
computations. The complete audit includes the generated finite-decision
declarations as well as the public density endpoints; see
[VERIFICATION.md](../../docs/VERIFICATION.md).

The final acceptance uses ordinary serial module builds, followed by the
real `lake --rehash --fail-fast build` for the complete default target,
then the complete declaration audit, exact main check and unchanged-source
SHA-256 gate. The final rehash is retained; it is not repeated for every
individual module command.
