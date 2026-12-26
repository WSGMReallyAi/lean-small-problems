# Checking the detector theorem

The main entry point is [DetectorUniversal](../../LeanSmallProblems/CHSH/DetectorUniversal.lean).
Use the [English manuscript](../../notes/chsh-detector.pdf) and [Chinese guide](../../notes/chsh-detector-cn.pdf) alongside the [actual declarations](detector.txt).
This is a mathematical draft for independent review. No priority or journal acceptance is claimed.

## Reproduction

Use Elan and a working Lean 4.37.0-rc1 toolchain. The accompanying manifest pins Mathlib at revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. From the project root, with access to fetch the pinned dependencies and the Mathlib cache on first use, run

```sh
lake exe cache get
bash scripts/chsh/check-detector.sh
```

If the dependencies and compiled Mathlib are already available, the second line suffices. The script builds the required target, regenerates the transcript in a temporary file, compares it with the checked-in transcript, shows the axiom counts and replays the modules in the Lean kernel. No precompiled project files are included in the review bundle. It contains the 17 detector files and the one project dependency, [SharedElimination](../../LeanSmallProblems/CHSH/SharedElimination.lean). Other work in the same repository is unnecessary.

To examine one claim without the script, run `lake build LeanSmallProblems.CHSH.DetectorUniversal`. In a file importing that module, use the following commands.

```lean
open CHSH.Detector
#print Local
#print Hull
#print UniversalNS
#print UniversalTensor
#check @mask_classification
#check @universal_independent
#check @universal_symmetric
#check @sharp_symmetric
#print axioms mask_classification
```

## Reading order

| Mathematical step | Files under LeanSmallProblems/CHSH | Principal checks |
|---|---|---|
| Probability, model, erasure | DetectorLaw, DetectorLocal | Prob.via_mass, NS, Local |
| Off, single and full stations | DetectorMask, DetectorTensor, DetectorEfficiency | remainder_mix, independent_iff, symmetric_iff |
| Local simulation | DetectorLocal, DetectorHull | massar_pironio, NS.local_of_hull |
| Signed price certificate | SharedElimination, DetectorHull | finite_eq_prices, hull_iff_prices |
| Binary block test | DetectorPair, DetectorEPR, DetectorProbe | fine_four, two_qubit_strategy, probe_estimate, charge_detects |
| Finite length obstruction | DetectorSeparation, DetectorNoSignal, DetectorThreshold | price_bound, hull_iff_probes, above_budget |
| Finite physical realization | DetectorParallel, DetectorWire, DetectorRealization | parallel_born, wire_born, apparatus_realizes, sharp_symmetric |
| From any real projective apparatus to the universal quantifier | DetectorBorn, DetectorUniversal | Experiment.ns, sandwich, mask_classification, universal_symmetric |

## Points worth challenging

* Does one draw of the full hidden table give all input and all partial-click marginals? The distinction between a single distribution and one distribution per input is central.
* Does the tensor witness use the original input sets? It allocates extra qubits and answers, with one final erasure per whole string. Independent per-bit erasure is a different experiment.
* Do the finite probes come from one state and one set of local families of self-adjoint projections? Check `Experiment`, `apparatus`, `Realizes` and the reset of unused output bits at idle parties.
* Only the **universal-locality predicates** are equivalent. The passage from finite real projections to intermediate quantum models uses the ordinary inclusions on paper. No equality between quantum correlation sets is asserted.
* In the transcript the outcome and local-basis universes of the two universal statements are fixed at the maximum of those of the parties and settings. This permits all finite sizes. The source-specific simulator is separately polymorphic.
* The budget is non-strict on the simulation side. A strict excess allows some finite witness size, which can depend on the excess. No uniform finite answer cap at the threshold is asserted.
* The main text uses a shorter witness code, whereas the Lean proof uses a separate ordered indicator bit per port and multiplicative penalties. Section 6 describes the two proofs. The reduced setting-dependent allocation, increasing-set test, TV formulas and resource bounds need their own mathematical checks.
* A successful kernel replay certifies the formal statements under their printed axioms. It cannot determine priority, physical relevance or agreement of the informal formulation with the definitions.
