import LeanSmallProblems.CHSH.DetectorMask
import LeanSmallProblems.CHSH.DetectorTensor
import LeanSmallProblems.CHSH.DetectorEfficiency
import LeanSmallProblems.CHSH.DetectorLaw
import LeanSmallProblems.CHSH.DetectorLocal
import LeanSmallProblems.CHSH.DetectorPair
import LeanSmallProblems.CHSH.DetectorEPR
import LeanSmallProblems.CHSH.DetectorProbe
import LeanSmallProblems.CHSH.DetectorHull
import LeanSmallProblems.CHSH.DetectorSeparation
import LeanSmallProblems.CHSH.DetectorNoSignal
import LeanSmallProblems.CHSH.DetectorThreshold
import LeanSmallProblems.CHSH.DetectorParallel
import LeanSmallProblems.CHSH.DetectorWire
import LeanSmallProblems.CHSH.DetectorRealization
import LeanSmallProblems.CHSH.DetectorBorn
import LeanSmallProblems.CHSH.DetectorUniversal
/- Statement audit. Print the actual model before the theorems about it. -/
set_option format.width 110
#print CHSH.Detector.Prob
#print CHSH.Detector.Prob.mass
#print CHSH.Detector.Prob.ofWeights
#print CHSH.Detector.Source
#print CHSH.Detector.Report
#print CHSH.Detector.Response
#print CHSH.Detector.ask
#print CHSH.Detector.blank
#print CHSH.Detector.NS
#print CHSH.Detector.Local
#print CHSH.Detector.Mask
#print CHSH.Detector.Stochastic
#print CHSH.Detector.Marks
#print CHSH.Detector.Single
#print CHSH.Detector.Allowed
#print CHSH.Detector.Legal
#print CHSH.Detector.flags
#print CHSH.Detector.Hull
#print CHSH.Detector.ValidPrice
#print CHSH.Detector.bit
#print CHSH.Detector.gate
#print CHSH.Detector.law
#print CHSH.Detector.cutoff
#print CHSH.Detector.need
#print CHSH.Detector.Experiment
#print CHSH.Detector.Experiment.born
#print CHSH.Detector.Experiment.source
#print CHSH.Detector.Realizes
#print CHSH.Detector.UniversalNS
#print CHSH.Detector.UniversalTensor
#print CHSH.Detector.Link
#print CHSH.Detector.Register
#print CHSH.Detector.apparatus
#print CHSH.Detector.probe
#print CHSH.Detector.pairMass
#print CHSH.Detector.fine
#print CHSH.Detector.block
#print CHSH.Detector.charge

set_option pp.universes true
set_option format.width 110
#check @CHSH.Detector.law_apply
#print axioms CHSH.Detector.law_apply
#check @CHSH.Detector.law_mass
#print axioms CHSH.Detector.law_mass
#check @CHSH.Detector.Simple.mono
#print axioms CHSH.Detector.Simple.mono
#check @CHSH.Detector.Mix.sum
#print axioms CHSH.Detector.Mix.sum
#check @CHSH.Detector.law_insert
#print axioms CHSH.Detector.law_insert
#check @CHSH.Detector.law_update
#print axioms CHSH.Detector.law_update
#check @CHSH.Detector.Mix.extend
#print axioms CHSH.Detector.Mix.extend
#check @CHSH.Detector.forget_law
#print axioms CHSH.Detector.forget_law
#check @CHSH.Detector.Mix.forget_one
#print axioms CHSH.Detector.Mix.forget_one
#check @CHSH.Detector.restrict_law
#print axioms CHSH.Detector.restrict_law
#check @CHSH.Detector.Mix.finite
#print axioms CHSH.Detector.Mix.finite
#check @CHSH.Detector.normalized_iff
#print axioms CHSH.Detector.normalized_iff
#check @CHSH.Detector.leading_insert
#print axioms CHSH.Detector.leading_insert
#check @CHSH.Detector.remainder_mix
#print axioms CHSH.Detector.remainder_mix
#check @CHSH.Detector.leading_identity
#print axioms CHSH.Detector.leading_identity
#check @CHSH.Detector.leading_mix
#print axioms CHSH.Detector.leading_mix
#check @CHSH.Detector.shifted_mix
#print axioms CHSH.Detector.shifted_mix
#check @CHSH.Detector.need_bounds
#print axioms CHSH.Detector.need_bounds
#check @CHSH.Detector.factor_bit
#print axioms CHSH.Detector.factor_bit
#check @CHSH.Detector.independent_simulation
#print axioms CHSH.Detector.independent_simulation
#check @CHSH.Detector.Simple.cost
#print axioms CHSH.Detector.Simple.cost
#check @CHSH.Detector.single_miss
#print axioms CHSH.Detector.single_miss
#check @CHSH.Detector.cost_times
#print axioms CHSH.Detector.cost_times
#check @CHSH.Detector.price_off
#print axioms CHSH.Detector.price_off
#check @CHSH.Detector.price_atom
#print axioms CHSH.Detector.price_atom
#check @CHSH.Detector.Mix.price_le
#print axioms CHSH.Detector.Mix.price_le
#check @CHSH.Detector.price_exact
#print axioms CHSH.Detector.price_exact
#check @CHSH.Detector.independent_cost
#print axioms CHSH.Detector.independent_cost
#check @CHSH.Detector.independent_iff
#print axioms CHSH.Detector.independent_iff
#check @CHSH.Detector.need_settings
#print axioms CHSH.Detector.need_settings
#check @CHSH.Detector.symmetric_iff
#print axioms CHSH.Detector.symmetric_iff
#check @CHSH.Detector.Prob.linear_sum
#print axioms CHSH.Detector.Prob.linear_sum
#check @CHSH.Detector.Prob.mono
#print axioms CHSH.Detector.Prob.mono
#check @CHSH.Detector.Prob.congr
#print axioms CHSH.Detector.Prob.congr
#check @CHSH.Detector.Prob.mass_nonneg
#print axioms CHSH.Detector.Prob.mass_nonneg
#check @CHSH.Detector.Prob.via_mass
#print axioms CHSH.Detector.Prob.via_mass
#check @CHSH.Detector.Prob.mass_sum
#print axioms CHSH.Detector.Prob.mass_sum
#check @CHSH.Detector.Prob.congr_on
#print axioms CHSH.Detector.Prob.congr_on
#check @CHSH.Detector.Prob.commute
#print axioms CHSH.Detector.Prob.commute
#check @CHSH.Detector.Prob.product_test
#print axioms CHSH.Detector.Prob.product_test
#check @CHSH.Detector.Prob.product_coord
#print axioms CHSH.Detector.Prob.product_coord
#check @CHSH.Detector.Prob.image_mass
#print axioms CHSH.Detector.Prob.image_mass
#check @CHSH.Detector.Prob.conditional_cancel
#print axioms CHSH.Detector.Prob.conditional_cancel
#check @CHSH.Detector.Prob.total_conditional
#print axioms CHSH.Detector.Prob.total_conditional
#check @CHSH.Detector.Prob.splice
#print axioms CHSH.Detector.Prob.splice
#check @CHSH.Detector.NS.common
#print axioms CHSH.Detector.NS.common
#check @CHSH.Detector.NS.star
#print axioms CHSH.Detector.NS.star
#check @CHSH.Detector.button_exists
#print axioms CHSH.Detector.button_exists
#check @CHSH.Detector.product_flags
#print axioms CHSH.Detector.product_flags
#check @CHSH.Detector.NS.rates
#print axioms CHSH.Detector.NS.rates
#check @CHSH.Detector.Local.combine
#print axioms CHSH.Detector.Local.combine
#check @CHSH.Detector.NS.simple
#print axioms CHSH.Detector.NS.simple
#check @CHSH.Detector.NS.local_of_mix
#print axioms CHSH.Detector.NS.local_of_mix
#check @CHSH.Detector.NS.local_of_cost
#print axioms CHSH.Detector.NS.local_of_cost
#check @CHSH.Detector.massar_pironio
#print axioms CHSH.Detector.massar_pironio
#check @CHSH.Detector.sign_sq
#print axioms CHSH.Detector.sign_sq
#check @CHSH.Detector.phase_sq
#print axioms CHSH.Detector.phase_sq
#check @CHSH.Detector.parity_sq
#print axioms CHSH.Detector.parity_sq
#check @CHSH.Detector.fine_lb
#print axioms CHSH.Detector.fine_lb
#check @CHSH.Detector.four_mul
#print axioms CHSH.Detector.four_mul
#check @CHSH.Detector.fine_four
#print axioms CHSH.Detector.fine_four
#check @CHSH.Detector.block_nonneg
#print axioms CHSH.Detector.block_nonneg
#check @CHSH.Detector.block_four
#print axioms CHSH.Detector.block_four
#check @CHSH.Detector.block_detects
#print axioms CHSH.Detector.block_detects
#check @CHSH.Detector.pairMass_nonneg
#print axioms CHSH.Detector.pairMass_nonneg
#check @CHSH.Detector.pairMass_left
#print axioms CHSH.Detector.pairMass_left
#check @CHSH.Detector.pairMass_right
#print axioms CHSH.Detector.pairMass_right
#check @CHSH.Detector.pairMass_sum
#print axioms CHSH.Detector.pairMass_sum
#check @CHSH.Detector.pair_fine
#print axioms CHSH.Detector.pair_fine
#check @CHSH.Detector.pair_fine_le
#print axioms CHSH.Detector.pair_fine_le
#check @CHSH.Detector.qubit_eq
#print axioms CHSH.Detector.qubit_eq
#check @CHSH.Detector.projector_pvm
#print axioms CHSH.Detector.projector_pvm
#check @CHSH.Detector.alice_pvm
#print axioms CHSH.Detector.alice_pvm
#check @CHSH.Detector.bob_pvm
#print axioms CHSH.Detector.bob_pvm
#check @CHSH.Detector.epr_unit
#print axioms CHSH.Detector.epr_unit
#check @CHSH.Detector.epr_born
#print axioms CHSH.Detector.epr_born
#check @CHSH.Detector.pairMass_eq_born
#print axioms CHSH.Detector.pairMass_eq_born
#check @CHSH.Detector.two_qubit_strategy
#print axioms CHSH.Detector.two_qubit_strategy
#check @CHSH.Detector.detected_ask
#print axioms CHSH.Detector.detected_ask
#check @CHSH.Detector.detected_blank
#print axioms CHSH.Detector.detected_blank
#check @CHSH.Detector.apart
#print axioms CHSH.Detector.apart
#check @CHSH.Detector.checkBlock_nonneg
#print axioms CHSH.Detector.checkBlock_nonneg
#check @CHSH.Detector.charge_nonneg
#print axioms CHSH.Detector.charge_nonneg
#check @CHSH.Detector.checkBlock_upper
#print axioms CHSH.Detector.checkBlock_upper
#check @CHSH.Detector.probe_estimate
#print axioms CHSH.Detector.probe_estimate
#check @CHSH.Detector.charge_detects
#print axioms CHSH.Detector.charge_detects
#check @CHSH.Detector.Allowed.plans
#print axioms CHSH.Detector.Allowed.plans
#check @CHSH.Detector.NS.local_of_hull
#print axioms CHSH.Detector.NS.local_of_hull
#check @CHSH.Detector.Hull.valid
#print axioms CHSH.Detector.Hull.valid
#check @CHSH.Detector.hull_of_prices
#print axioms CHSH.Detector.hull_of_prices
#check @CHSH.Detector.hull_iff_prices
#print axioms CHSH.Detector.hull_iff_prices
#check @CHSH.Detector.normOne_nonneg
#print axioms CHSH.Detector.normOne_nonneg
#check @CHSH.Detector.ValidPrice.deterministic
#print axioms CHSH.Detector.ValidPrice.deterministic
#check @CHSH.Detector.price_bound
#print axioms CHSH.Detector.price_bound
#check @CHSH.Detector.hull_of_probes
#print axioms CHSH.Detector.hull_of_probes
#check @CHSH.Detector.finite_witness
#print axioms CHSH.Detector.finite_witness
#check @CHSH.Detector.Prob.product_redact
#print axioms CHSH.Detector.Prob.product_redact
#check @CHSH.Detector.pair_first
#print axioms CHSH.Detector.pair_first
#check @CHSH.Detector.pair_second
#print axioms CHSH.Detector.pair_second
#check @CHSH.Detector.pair_redact
#print axioms CHSH.Detector.pair_redact
#check @CHSH.Detector.probe_ns
#print axioms CHSH.Detector.probe_ns
#check @CHSH.Detector.hull_iff_probes
#print axioms CHSH.Detector.hull_iff_probes
#check @CHSH.Detector.probes_complete
#print axioms CHSH.Detector.probes_complete
#check @CHSH.Detector.fraction_bit
#print axioms CHSH.Detector.fraction_bit
#check @CHSH.Detector.fraction_bounds
#print axioms CHSH.Detector.fraction_bounds
#check @CHSH.Detector.Single.fraction_le
#print axioms CHSH.Detector.Single.fraction_le
#check @CHSH.Detector.Allowed.simple
#print axioms CHSH.Detector.Allowed.simple
#check @CHSH.Detector.Hull.to_mix
#print axioms CHSH.Detector.Hull.to_mix
#check @CHSH.Detector.independent_stochastic
#print axioms CHSH.Detector.independent_stochastic
#check @CHSH.Detector.probes_iff_mix
#print axioms CHSH.Detector.probes_iff_mix
#check @CHSH.Detector.probes_iff_cost
#print axioms CHSH.Detector.probes_iff_cost
#check @CHSH.Detector.above_budget
#print axioms CHSH.Detector.above_budget
#check @CHSH.Detector.common_threshold
#print axioms CHSH.Detector.common_threshold
#check @CHSH.Detector.Experiment.positive
#print axioms CHSH.Detector.Experiment.positive
#check @CHSH.Detector.sum_product_swap
#print axioms CHSH.Detector.sum_product_swap
#check @CHSH.Detector.tensorOp_mul
#print axioms CHSH.Detector.tensorOp_mul
#check @CHSH.Detector.tensorOp_herm
#print axioms CHSH.Detector.tensorOp_herm
#check @CHSH.Detector.tensorOp_sum
#print axioms CHSH.Detector.tensorOp_sum
#check @CHSH.Detector.parallel_born
#print axioms CHSH.Detector.parallel_born
#check @CHSH.Detector.place_src
#print axioms CHSH.Detector.place_src
#check @CHSH.Detector.place_dst
#print axioms CHSH.Detector.place_dst
#check @CHSH.Detector.place_inj
#print axioms CHSH.Detector.place_inj
#check @CHSH.Detector.wireState_sum
#print axioms CHSH.Detector.wireState_sum
#check @CHSH.Detector.wireState_unit
#print axioms CHSH.Detector.wireState_unit
#check @CHSH.Detector.idle_pvm
#print axioms CHSH.Detector.idle_pvm
#check @CHSH.Detector.portBit_eq
#print axioms CHSH.Detector.portBit_eq
#check @CHSH.Detector.wireObs_pvm
#print axioms CHSH.Detector.wireObs_pvm
#check @CHSH.Detector.two_entries
#print axioms CHSH.Detector.two_entries
#check @CHSH.Detector.wire_product
#print axioms CHSH.Detector.wire_product
#check @CHSH.Detector.wire_born_on
#print axioms CHSH.Detector.wire_born_on
#check @CHSH.Detector.wire_born_off
#print axioms CHSH.Detector.wire_born_off
#check @CHSH.Detector.wire_born
#print axioms CHSH.Detector.wire_born
#check @CHSH.Detector.showBits_eq_iff
#print axioms CHSH.Detector.showBits_eq_iff
#check @CHSH.Detector.apparatus_realizes
#print axioms CHSH.Detector.apparatus_realizes
#check @CHSH.Detector.finite_projective_witness
#print axioms CHSH.Detector.finite_projective_witness
#check @CHSH.Detector.sharp_independent
#print axioms CHSH.Detector.sharp_independent
#check @CHSH.Detector.sharp_symmetric
#print axioms CHSH.Detector.sharp_symmetric
#check @CHSH.Detector.Experiment.joint_positive
#print axioms CHSH.Detector.Experiment.joint_positive
#check @CHSH.Detector.Experiment.born_eq
#print axioms CHSH.Detector.Experiment.born_eq
#check @CHSH.Detector.Experiment.born_nonneg
#print axioms CHSH.Detector.Experiment.born_nonneg
#check @CHSH.Detector.Experiment.born_sum
#print axioms CHSH.Detector.Experiment.born_sum
#check @CHSH.Detector.Experiment.realizes
#print axioms CHSH.Detector.Experiment.realizes
#check @CHSH.Detector.Experiment.product_test
#print axioms CHSH.Detector.Experiment.product_test
#check @CHSH.Detector.Experiment.ns
#print axioms CHSH.Detector.Experiment.ns
#check @CHSH.Detector.Realizes.eq_source
#print axioms CHSH.Detector.Realizes.eq_source
#check @CHSH.Detector.UniversalNS.tensor
#print axioms CHSH.Detector.UniversalNS.tensor
#check @CHSH.Detector.UniversalTensor.probes
#print axioms CHSH.Detector.UniversalTensor.probes
#check @CHSH.Detector.Hull.universalNS
#print axioms CHSH.Detector.Hull.universalNS
#check @CHSH.Detector.sandwich
#print axioms CHSH.Detector.sandwich
#check @CHSH.Detector.tensor_iff_hull
#print axioms CHSH.Detector.tensor_iff_hull
#check @CHSH.Detector.ns_iff_hull
#print axioms CHSH.Detector.ns_iff_hull
#check @CHSH.Detector.mask_classification
#print axioms CHSH.Detector.mask_classification
#check @CHSH.Detector.universal_independent
#print axioms CHSH.Detector.universal_independent
#check @CHSH.Detector.universal_symmetric
#print axioms CHSH.Detector.universal_symmetric
