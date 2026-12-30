# Independent theorem verification: pinned shared dependency setup

This directory supplies the shared build helper and exact Lake dependency
lock for the two independent projects:

* [Effective ABC](../openai-abc/README.md)
* [Moving binary forms](../moving-binary-forms/README.md)

## Exact versions and attribution

* Lean: leanprover/lean4:v4.34.1 (compiler commit 5045d0056413266e57c625dcd7c365b10e377c52).
* Mathlib: [d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
* OpenAI Math: [0364b3e06d1c3b91010358658966a9ae79491f15](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15), source under `lean/OAI`.
  Upstream contributors retain credit for the original underlying
  proof. Upstream source is distributed under Apache-2.0; see
  [UPSTREAM-LICENSE.txt](UPSTREAM-LICENSE.txt). This project fetches
  the original sources, preserving their copyright and authorship
  notices. New files are provided under the parent repository's
  Apache-2.0 license.

Each theorem folder lists its exact upstream entry points and the
transitive OAI source paths used by the sparse checkout. The shared
Lake manifest pins all Mathlib dependencies. No generated binaries,
secrets, unrelated private research records, or existing-project
configuration changes are included.

## Building

Install the pinned lean toolchain using elan; ensure Lean 4.34.1 and
its Lake are selected from the command line. From a theorem directory,
run `bash verify.sh [new-build-directory]`. It will (1) fetch the
fixed OpenAI source closure; (2) obtain locked dependencies and
Mathlib cache; (3) kernel-build the **actual** upstream theorem
dependencies; (4) recompile every listed new proof module; and
(5) verify that all printed axiom sets are contained in the standard
whitelist. No main-project toolchain or source is modified.

To build both in a single fresh workspace (sharing upstream build
work), from this common directory:

```bash
bash verify.sh /path/to/new-build ../openai-abc ../moving-binary-forms
```

For offline verification with trusted existing checkouts, the helper
supports optional environment variables `OPENAI_SOURCE_CACHE` and
`MATHLIB_PACKAGES_CACHE`. The first must point to a clean checkout at
the exact OpenAI commit, with the listed source paths present; the
second must contain the exact locked Mathlib and transitive dependency
checkouts. The helper verifies their source revisions and tracked-file
cleanliness. It copies the OpenAI source and creates a **fresh** build
directory, reusing only the external Mathlib dependency cache.
No compiled OpenAI or new theorem proof is reused.

The project-specific `verification.log` files record the kernel
axiom audits for the exact publication sources, freshly compiled in a
separate output directory against the already kernel-built pinned
upstream proofs. A full fresh upstream build is reproducible with the
helper above.
The common helper retains complete build output inside the new
workspace. An axiom audit certifies the Lean declarations and their
transitive dependencies; it is not automatically a guarantee that a
different paper's informal statement agrees with the formalized one.

The parent research repository currently pins a different Lean
version. These independent projects do not change that. Integrating
the proofs into a newer-toolchain project would require an explicit
compatible port/recheck, not cross-version use of `.olean` files.
