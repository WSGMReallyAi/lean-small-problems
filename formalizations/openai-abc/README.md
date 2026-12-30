# Effective ABC input (Lean)

This package exposes the unconditional proof in the pinned OpenAI Math
source as two directly importable Lean theorems:

* `OpenAIAbc.explicitAbc`:
  for every real δ>0 and positive coprime natural a,b with a+b=c,
  `c ≤ cutoff(δ) * rad(a*b*c)^(1+δ)`.
* `OpenAIAbc.abcAtInverseNat`: the instance δ=1/r for every positive
  natural r, convenient for discrete exponent calculations.

The cutoff is upstream's **explicit** natural cutoff; no fresh
numerical optimization is claimed. Credit for the upstream proof belongs
to OpenAI Math and its upstream contributors. These are reusable
interfaces and kernel verification, not a claim of discovering ABC
independently.

## Reproduce independently

From this directory run:

```bash
# Install/select the pinned Lean if using elan:
elan toolchain install leanprover/lean4:v4.34.1
bash verify.sh
# Or specify a new directory with space for downloaded dependencies:
bash verify.sh /path/to/new-build
```

Requires Git, Python 3, Bash, internet access for the exact source commits
and Mathlib cache, and sufficient disk space. The script creates a new
workspace and does not use or change the parent repository's Lean
configuration. It builds the actual transitive upstream proof from
source, compiles `OpenAIAbc.lean`, and audits the kernel axiom lists.
See [common verification instructions](../openai-common/README.md).
Expected allowed axioms: `propext, Classical.choice, Quot.sound`; no
unproved number-theory axiom or `sorryAx`.

This is independent of Erdős #677 or any other result in the parent
repository. The theorem can be reused independently or later connected
to compatible research code.
