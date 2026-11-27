# Final acceptance procedure

The acceptance driver is `scripts/verify.py`. It checks an unchanged source
snapshot through a real Lake build, a complete declaration axiom audit and
an exact main-theorem typecheck. Preparing the driver, generating an
aggregate import or passing a preflight is not a proof of the main theorem.

## Module-system verification

The [verification report](../verification/runs/20261127T145415.431697Z-24344/report.json)
at proof source commit `868ea45fb5906315a676530189003d37927e21fb` records a
successful default build, 313 individually built proof modules and 340 input
files with matching SHA-256 hashes before and after verification. The full
[declaration audit](../verification/runs/20261127T145415.431697Z-24344/0318-all-axioms.log)
covers 11,338 declarations, including 9,395 theorems and 7,342 private
declarations. The categories overlap. The [last check](../verification/runs/20261127T145415.431697Z-24344/0319-main-theorem.log)
reports the permitted axioms for the library theorem and its ordinary-limit
form in Solution. Comparator's independent kernel replay is a separate
step in the Linux workflow.

## Recorded run of the original source snapshot

The following counts refer to source commit `a05bcf61c18bad22a9ee400edd223997929c64a9`.
The [workflow](https://github.com/xliu2022/single-spectrum-lean/actions/workflows/verify.yml)
provides the build, proof audit and Comparator results for subsequent commits.

The [archived report](../verification/runs/20261127T101746.308082Z-5/report.json)
records the following accepted run:

| Item | Value |
| --- | --- |
| Run identifier | `20261127T101746.308082Z-5` |
| Finished at, UTC | `2026-11-27T10:24:00.139055+00:00` |
| `mode` / `status` | `verify` / `verified` |
| `verification_passed` / `main_theorem_proved` | `true` / `true` |
| `all_axioms_audit_passed` / `main_typecheck_succeeded` | `true` / `true` |
| `source_unchanged` | `true` |
| Project modules built | 312 |
| Project modules present in the axiom audit | 312 |
| Declarations audited | 11,269 |
| Theorem declarations | 9,333 |
| Private declarations | 7,515 |
| Sum of serial Lake build-command durations | 361.481 seconds |
| Elapsed time of the whole verification run | 373.831 seconds |

The declaration counts come from the actual `SINGLE_SPECTRUM_AXIOM_AUDIT_PASS`
marker in the [complete audit log](../verification/runs/20261127T101746.308082Z-5/0317-all-axioms.log). The theorem
and private subsets may overlap. The [exact main log](../verification/runs/20261127T101746.308082Z-5/0318-main-theorem.log)
comes from the canonical program specified in gate 6 below. Build duration
is the sum of the `seconds` entries for the module and default-target Lake
build commands; total elapsed time is the difference between the report's
start and finish timestamps. Neither is a claim about CPU time or the
duration of earlier proof development and numerical search.

## Gates

The driver checks all of the following before recording completion:

1. `lean-toolchain`, the Mathlib requirement, and the package manifest match
   the pinned Lean `v4.35.0-rc2` and Mathlib revision
   `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
2. Every library module belongs to the import closure of `SingleSpectrum.lean`.
   The verifier also builds and audits `Solution.lean`. The independent
   Challenge is a separate default Lake target.
3. The actual Lean executable and Mathlib checkout match those pins, and
   Mathlib has no tracked modifications.
4. Every project module builds successfully using the normal serial module
   command. The real default Lake target then builds successfully with
   `--rehash`, rechecking the full aggregate before the audits.
5. `audit/AllAxioms.lean` succeeds and emits its completion marker. It selects
   declarations by their owning module, including private and generated
   declarations, and uses `Lean.collectAxioms` on their transitive dependencies.
   The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
6. The exact `audit/MainTheorem.lean` program actually exits successfully:

   ```lean
   module

   import SingleSpectrum
   import Solution

   example : SingleSpectrum.PaperMainStatement := SingleSpectrum.paper_main

   #print axioms SingleSpectrum.paper_main
   #print axioms SingleSpectrum.interval_in_closure_of_single_turan_densities
   ```

7. The source-file set and SHA-256 hashes are unchanged across the run.
   This includes all project sources, every Lean audit, the driver, and the
   toolchain/build manifests. Added and removed files count as changes.

`main_theorem_proved` becomes `true` only when all these gates pass. In
particular, an axiom audit of a conditional theorem does not discharge its
parameters, and an absent `paper_main` cannot pass the exact typecheck.
Kernel-checked `decide` auxiliaries are included by module ownership;
`native_decide`, custom axioms, and unfinished proof escapes are rejected.
Every Lean source uses the module system. The all-declaration audit explicitly
imports each proof module with `import all`, which includes private helpers
and generated decision proofs. The driver checks that the list covers the
whole proof library and the Solution. Comparator separately matches the
independent Challenge and Solution and rechecks the exported proof.

## Preparation without running Lean

After the last new mathematical module is added, refresh the aggregate:

```bash
python3 scripts/verify.py --refresh-aggregate
python3 scripts/verify.py --preflight-only
```

Both commands explicitly report `main_theorem_proved=false`. They do not
invoke Lean or Lake. Regeneration happens before a subsequent verification
snapshot; the verification itself never rewrites mathematical sources.

## Serial Lake execution

First finish every independently launched Lean or Lake process and stop
editing the sources. Make the pinned toolchain and its dependency cache
available, then run:

```bash
LEAN_NUM_THREADS=1 python3 scripts/verify.py
```

If the toolchain binaries are not on `PATH`, pass the actual pinned Lake
executable with `--lake /absolute/path/to/lean-4.35.0-rc2-linux/bin/lake`.

The driver forces `LEAN_NUM_THREADS=1`, computes a topological order, and
waits for each command to exit before starting the next:

```text
lake --fail-fast build +SingleSpectrum.SomeModule:olean
```

Thus independent project modules are not submitted in one large Lake
batch; each project prerequisite is built before its importer. Individual
module commands omit `--rehash`, avoiding repeated reads of the same
dependency artifacts. In the pinned Lake implementation, source inputs
are hashed when fetched and a newly built output invalidates its cached
hash. The final command retains the explicit full-aggregate rehash:

```text
lake --rehash --fail-fast build
```

This command confirms the genuine package/default target and rehashes
its dependency artifacts before either audit. Only this final default
build uses `--rehash`; the source-file SHA-256 gate remains unchanged.
The two audit commands then run with Lean's `-j1` option. The pinned
Lake CLI has no `lake build -j1` option; the script does not rely on
that unsupported spelling.

The verifier's file lock prevents two copies of the driver from running
at once. It does not stop a separately launched editor or compiler, so the
team's single-compiler handoff still applies. Dependencies should be cached
before acceptance; a missing dependency may require its own Lake build.

## Reports and failures

The latest report is `verification/report.json`. Each run also retains its
own report and command logs under `verification/runs/`. Reports start with
all completion flags false. Each command records its arguments, exit code,
duration, and log path. Failed builds, failed audits, interrupted commands,
missing completion markers, or changed sources produce a nonzero exit and
retain a failure report. No failed or preparation-only run is a main-theorem
verification.
