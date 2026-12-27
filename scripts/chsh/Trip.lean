import LeanSmallProblems.CHSH.Parabola
import LeanSmallProblems.CHSH.TripTangent
import LeanSmallProblems.CHSH.TripCurve
import LeanSmallProblems.CHSH.TripCertificate
import LeanSmallProblems.CHSH.TripMatched
import LeanSmallProblems.CHSH.TripPositive
import LeanSmallProblems.CHSH.TripOverlap
import LeanSmallProblems.CHSH.TripTwoTests
import LeanSmallProblems.CHSH.TripProjection
import LeanSmallProblems.CHSH.TripSupport
import LeanSmallProblems.CHSH.TripPauli
import LeanSmallProblems.CHSH.TripState
import LeanSmallProblems.CHSH.TripPrice
import LeanSmallProblems.CHSH.TripAnisotropy
import LeanSmallProblems.CHSH.TripMeans
import LeanSmallProblems.CHSH.TripKernel
import LeanSmallProblems.CHSH.TripMoment
import LeanSmallProblems.CHSH.TripDirection
import LeanSmallProblems.CHSH.TripClassification
import LeanSmallProblems.CHSH.TripGaps
import LeanSmallProblems.CHSH.TripLocal
import LeanSmallProblems.CHSH.TripBalance
import LeanSmallProblems.CHSH.TripCoherence
import LeanSmallProblems.CHSH.TripDefect
import LeanSmallProblems.CHSH.TripEnergy
import LeanSmallProblems.CHSH.TripAverage
import LeanSmallProblems.CHSH.TripBlock
import LeanSmallProblems.CHSH.TripSquares
import LeanSmallProblems.CHSH.TripTransfer
import LeanSmallProblems.CHSH.TripTwoLaws
import LeanSmallProblems.CHSH.TripPenalty
import LeanSmallProblems.CHSH.TripShift
import LeanSmallProblems.CHSH.TripEnvelope
import LeanSmallProblems.CHSH.TripFive
import LeanSmallProblems.CHSH.TripOrder
import LeanSmallProblems.CHSH.TripPlan
import LeanSmallProblems.CHSH.TripSupply
import LeanSmallProblems.CHSH.TripRequests
import LeanSmallProblems.CHSH.TripSeparated
import LeanSmallProblems.CHSH.TripPrior
import LeanSmallProblems.CHSH.TripDouble
import LeanSmallProblems.CHSH.TripPath
import LeanSmallProblems.CHSH.TripAxes
import LeanSmallProblems.CHSH.TripAxial
import LeanSmallProblems.CHSH.TripProfiles
import LeanSmallProblems.CHSH.TripQuadrupole
import LeanSmallProblems.CHSH.TripNormal
import LeanSmallProblems.CHSH.TripSingle

/- Statement audit. Show the model, then all public theorem types and axiom dependencies. -/
set_option format.width 110
set_option pp.universes true
#print CHSH.Trip.Bounded
#print CHSH.Trip.loss
#print CHSH.Trip.floorAt
#print CHSH.Trip.Certificate
#print CHSH.Trip.Effect
#print CHSH.Trip.Weights
#print CHSH.Trip.error
#print CHSH.Trip.frameWeight
#print CHSH.Trip.rad
#print CHSH.Trip.optimum
#print CHSH.Trip.W.Vec
#print CHSH.Trip.W.X
#print CHSH.Trip.W.Y
#print CHSH.Trip.W.Z
#print CHSH.Trip.W.Imag
#print CHSH.Trip.W.realKet
#print CHSH.Trip.W.S
#print CHSH.Trip.W.psi
#print CHSH.Trip.W.Choice
#print CHSH.Trip.W.Law
#print CHSH.Trip.W.drift
#print CHSH.Trip.W.E
#print CHSH.Trip.W.EV
#print CHSH.Trip.W.EE
#print CHSH.Trip.W.Projection
#print CHSH.Trip.W.hSq
#print CHSH.Trip.W.SpaceProj
#print CHSH.Trip.W.Isotropic
#print CHSH.Trip.W.Congruent
#print CHSH.Trip.W.Game
#print CHSH.Trip.W.Game.value
#print CHSH.Trip.W.Game.gapSq
#print CHSH.Trip.Block.Q
#print CHSH.Trip.Block.Law
#print CHSH.Trip.Block.energy
#print CHSH.Trip.Block.charge
#print CHSH.Trip.W.Envelope
#print CHSH.Trip.W.feature
#print CHSH.Trip.W.device
#print CHSH.Trip.W.Meets
#print CHSH.Trip.W.Both
#print CHSH.Trip.W.Supported
#print CHSH.Trip.W.Game.separate
#print CHSH.Trip.W.prior
#print CHSH.Trip.W.MinAt
#print CHSH.Trip.Path.Flip
#print CHSH.Trip.Path.Law
#print CHSH.Trip.W.Balanced
#print CHSH.Trip.W.Axial
#print CHSH.Trip.W.blend
#print CHSH.Trip.W.AverageAt
set_option pp.universes false

#check @CHSH.Parabola.Witness.sum
#check @CHSH.Parabola.above_convex
#check @CHSH.Parabola.Tests.disjoint
#check @CHSH.Parabola.Tests.exists_witness
#check @CHSH.Parabola.criterion
#check @CHSH.Trip.Bounded.nonneg
#check @CHSH.Trip.Bounded.le
#check @CHSH.Trip.add_apply
#check @CHSH.Trip.score
#check @CHSH.Trip.box
#check @CHSH.Trip.compact
#check @CHSH.Trip.homogeneous
#check @CHSH.Trip.add_symm
#check @CHSH.Trip.norm_D
#check @CHSH.Trip.perturb
#check @CHSH.Trip.tangent
#check @CHSH.Trip.floor_le
#check @CHSH.Trip.floor_linear
#check @CHSH.Trip.floor_end
#check @CHSH.Trip.scaled_loss
#check @CHSH.Trip.price
#check @CHSH.Trip.price_eq
#check @CHSH.Trip.contact
#check @CHSH.Trip.Certificate.terminal
#check @CHSH.Trip.Certificate.upper
#check @CHSH.Trip.Certificate.minimum
#check @CHSH.Trip.Certificate.result
#check @CHSH.Trip.total_apply
#check @CHSH.Trip.total_score
#check @CHSH.Trip.variance
#check @CHSH.Trip.total_bounded
#check @CHSH.Trip.variance_errors
#check @CHSH.Trip.matched_sq
#check @CHSH.Trip.of_comparison
#check @CHSH.Trip.Effect.nonneg
#check @CHSH.Trip.Effect.le
#check @CHSH.Trip.Effect.decrease
#check @CHSH.Trip.Effect.joint_nonneg
#check @CHSH.Trip.error_apply
#check @CHSH.Trip.error_value
#check @CHSH.Trip.error_effect
#check @CHSH.Trip.error_commute
#check @CHSH.Trip.error_product
#check @CHSH.Trip.error_pair
#check @CHSH.Trip.errors_apply
#check @CHSH.Trip.errors_score
#check @CHSH.Trip.errors_diag
#check @CHSH.Trip.errors_mix
#check @CHSH.Trip.compare_scalar
#check @CHSH.Trip.overlap_certificate
#check @CHSH.Trip.overlap_bound
#check @CHSH.Trip.budget_errors
#check @CHSH.Trip.two_tests
#check @CHSH.Trip.budget_certificate
#check @CHSH.Trip.budget_bound
#check @CHSH.Trip.projection
#check @CHSH.Trip.mass_scaled
#check @CHSH.Trip.frame_weights
#check @CHSH.Trip.frame_total
#check @CHSH.Trip.frame_budget
#check @CHSH.Trip.frame_score
#check @CHSH.Trip.frame_certificate
#check @CHSH.Trip.floor_zero
#check @CHSH.Trip.frame_bound
#check @CHSH.Trip.rad_sq
#check @CHSH.Trip.rad_eq
#check @CHSH.Trip.slope
#check @CHSH.Trip.supporting
#check @CHSH.Trip.win_bound
#check @CHSH.Trip.frame_win
#check @CHSH.Trip.pauli_win
#check @CHSH.Trip.W.dot_vec
#check @CHSH.Trip.W.imag_apply
#check @CHSH.Trip.W.base
#check @CHSH.Trip.W.Imag.lifted
#check @CHSH.Trip.W.sigma_apply
#check @CHSH.Trip.W.Imag.symm
#check @CHSH.Trip.W.Imag.anti
#check @CHSH.Trip.W.Imag.obs
#check @CHSH.Trip.W.sigma_comm
#check @CHSH.Trip.W.phase
#check @CHSH.Trip.W.obs_neg
#check @CHSH.Trip.W.pair_law
#check @CHSH.Trip.W.raw_norm
#check @CHSH.Trip.W.raw_left
#check @CHSH.Trip.W.raw_right
#check @CHSH.Trip.W.psi_unit
#check @CHSH.Trip.W.psi_left
#check @CHSH.Trip.W.psi_right
#check @CHSH.Trip.W.choose
#check @CHSH.Trip.W.Choice.gain_pos
#check @CHSH.Trip.W.Choice.hit
#check @CHSH.Trip.W.opt_le
#check @CHSH.Trip.W.Choice.diff
#check @CHSH.Trip.W.Choice.exact
#check @CHSH.Trip.W.every_direction
#check @CHSH.Trip.W.Law.constant
#check @CHSH.Trip.W.Law.perturbation
#check @CHSH.Trip.W.Law.improve
#check @CHSH.Trip.W.Law.move
#check @CHSH.Trip.W.E_add
#check @CHSH.Trip.W.E_sub
#check @CHSH.Trip.W.E_neg
#check @CHSH.Trip.W.E_l
#check @CHSH.Trip.W.E_r
#check @CHSH.Trip.W.E_div
#check @CHSH.Trip.W.E_const
#check @CHSH.Trip.W.E_congr
#check @CHSH.Trip.W.E_support
#check @CHSH.Trip.W.E_mono
#check @CHSH.Trip.W.E_nn
#check @CHSH.Trip.W.E_eq_zero
#check @CHSH.Trip.W.E_swap
#check @CHSH.Trip.W.EE_mono
#check @CHSH.Trip.W.EV_left
#check @CHSH.Trip.W.EV_right
#check @CHSH.Trip.W.EV_bound
#check @CHSH.Trip.W.Projection.move
#check @CHSH.Trip.W.Projection.idem
#check @CHSH.Trip.W.Projection.residual
#check @CHSH.Trip.W.Projection.inner_residual
#check @CHSH.Trip.W.Projection.extend
#check @CHSH.Trip.W.project
#check @CHSH.Trip.W.SpaceProj.paired
#check @CHSH.Trip.W.SpaceProj.norm_id
#check @CHSH.Trip.W.SpaceProj.cost
#check @CHSH.Trip.W.SpaceProj.fee
#check @CHSH.Trip.W.hSq_nn
#check @CHSH.Trip.W.equal_energy
#check @CHSH.Trip.W.of_flat
#check @CHSH.Trip.W.Isotropic.polar
#check @CHSH.Trip.W.upper
#check @CHSH.Trip.W.build_value
#check @CHSH.Trip.W.baseline
#check @CHSH.Trip.W.strict
#check @CHSH.Trip.W.finite_test
#check @CHSH.Trip.W.classification
#check @CHSH.Trip.W.gap_row
#check @CHSH.Trip.W.combined_error
#check @CHSH.Trip.W.Game.ref_sq
#check @CHSH.Trip.W.Game.ref_iso
#check @CHSH.Trip.W.Game.ref_norm
#check @CHSH.Trip.W.Game.both_bound
#check @CHSH.Trip.W.Game.rGap_pos
#check @CHSH.Trip.W.Game.rGap_sq
#check @CHSH.Trip.W.Game.vecGap_bound
#check @CHSH.Trip.W.Game.rGap_expand
#check @CHSH.Trip.W.Game.left_res
#check @CHSH.Trip.W.Game.right_res
#check @CHSH.Trip.W.Game.mix_le
#check @CHSH.Trip.W.Game.diag
#check @CHSH.Trip.W.unit_dot
#check @CHSH.Trip.W.Game.norm_actor
#check @CHSH.Trip.W.Game.gram
#check @CHSH.Trip.W.Game.local_forced
#check @CHSH.Trip.W.Game.mixed_identity
#check @CHSH.Trip.W.Game.balance_bound
#check @CHSH.Trip.W.Game.near_diag
#check @CHSH.Trip.W.Game.near
#check @CHSH.Trip.W.form_id
#check @CHSH.Trip.W.left_expand
#check @CHSH.Trip.W.Projection.swap
#check @CHSH.Trip.W.Projection.swapD
#check @CHSH.Trip.W.Projection.absorb
#check @CHSH.Trip.W.Projection.sq
#check @CHSH.Trip.W.Projection.residual_sq
#check @CHSH.Trip.W.Projection.bounds
#check @CHSH.Trip.W.Projection.vanish
#check @CHSH.Trip.W.Projection.diff
#check @CHSH.Trip.W.Projection.cross_le
#check @CHSH.Trip.W.Game.gram_mul
#check @CHSH.Trip.W.Game.vanish
#check @CHSH.Trip.W.Game.complement
#check @CHSH.Trip.W.rate_four
#check @CHSH.Trip.W.young_one
#check @CHSH.Trip.W.young_pair
#check @CHSH.Trip.W.Game.symm_sum
#check @CHSH.Trip.W.Game.rho_le
#check @CHSH.Trip.W.Game.price
#check @CHSH.Trip.W.Game.energy
#check @CHSH.Trip.W.weights
#check @CHSH.Trip.W.Game.boundedM
#check @CHSH.Trip.W.Game.boundedN
#check @CHSH.Trip.W.Game.total_eq
#check @CHSH.Trip.W.Game.applyM
#check @CHSH.Trip.W.Game.applyN
#check @CHSH.Trip.W.Game.mix_resp
#check @CHSH.Trip.W.Game.average_eq
#check @CHSH.Trip.W.Game.average_norm
#check @CHSH.Trip.W.Game.joint_bound
#check @CHSH.Trip.W.Game.gap_identity
#check @CHSH.Trip.W.Game.pair_account
#check @CHSH.Trip.W.Game.gap_account
#check @CHSH.Trip.Block.shift
#check @CHSH.Trip.Block.energy_bound
#check @CHSH.Trip.Block.scalar_charge
#check @CHSH.Trip.Block.charge_bound
#check @CHSH.Trip.Block.polar_identity
#check @CHSH.Trip.Block.equality
#check @CHSH.Trip.Block.energy_nn
#check @CHSH.Trip.Block.charge_nn
#check @CHSH.Trip.Block.support
#check @CHSH.Trip.W.E_interchange
#check @CHSH.Trip.W.action_flip
#check @CHSH.Trip.W.action_absorb
#check @CHSH.Trip.W.action_bound
#check @CHSH.Trip.W.t_proj
#check @CHSH.Trip.W.Game.reconstructA
#check @CHSH.Trip.W.Game.agg
#check @CHSH.Trip.W.Game.agg_symm
#check @CHSH.Trip.W.Game.agg_spin
#check @CHSH.Trip.W.Game.polar_cross
#check @CHSH.Trip.W.Game.paired_laws
#check @CHSH.Trip.W.block_form
#check @CHSH.Trip.W.Game.operator_block
#check @CHSH.Trip.W.accounting
#check @CHSH.Trip.W.Game.joint_nn
#check @CHSH.Trip.W.Game.gap_nn
#check @CHSH.Trip.W.Game.penalty
#check @CHSH.Trip.W.Game.mixed
#check @CHSH.Trip.W.slopeCost_bound
#check @CHSH.Trip.W.shift_account
#check @CHSH.Trip.W.shifted_contact
#check @CHSH.Trip.W.Envelope.boundary
#check @CHSH.Trip.W.Envelope.result
#check @CHSH.Trip.W.Game.envelope
#check @CHSH.Trip.W.Game.value_loss
#check @CHSH.Trip.W.Game.stability
#check @CHSH.Trip.W.feature_eval
#check @CHSH.Trip.W.turn_pair
#check @CHSH.Trip.W.turn_entry
#check @CHSH.Trip.W.axes_gram
#check @CHSH.Trip.W.dot_five
#check @CHSH.Trip.W.entries
#check @CHSH.Trip.W.coef_id
#check @CHSH.Trip.W.coef_bounds
#check @CHSH.Trip.W.EV_apply
#check @CHSH.Trip.W.coef_mean
#check @CHSH.Trip.W.moment_features
#check @CHSH.Trip.W.upper_features
#check @CHSH.Trip.W.drift_features
#check @CHSH.Trip.W.detector
#check @CHSH.Trip.W.Choice.gain_sq
#check @CHSH.Trip.W.spread_le
#check @CHSH.Trip.W.drift_le
#check @CHSH.Trip.W.reach
#check @CHSH.Trip.W.lower
#check @CHSH.Trip.W.order
#check @CHSH.Trip.W.act_obs
#check @CHSH.Trip.W.act_comm
#check @CHSH.Trip.W.act_pair
#check @CHSH.Trip.W.pair_plan
#check @CHSH.Trip.W.cost_pos
#check @CHSH.Trip.W.feature_dot
#check @CHSH.Trip.W.vector_norm
#check @CHSH.Trip.W.device_unit
#check @CHSH.Trip.W.left0_id
#check @CHSH.Trip.W.right0_id
#check @CHSH.Trip.W.readout
#check @CHSH.Trip.W.supply
#check @CHSH.Trip.W.Choice.interior
#check @CHSH.Trip.W.Choice.baseline_value
#check @CHSH.Trip.W.Meets.gain
#check @CHSH.Trip.W.scale_lemma
#check @CHSH.Trip.W.realizes
#check @CHSH.Trip.W.lower_loss
#check @CHSH.Trip.W.block_loss
#check @CHSH.Trip.W.block_max
#check @CHSH.Trip.W.Game.split_upper
#check @CHSH.Trip.W.split_baseline
#check @CHSH.Trip.W.denom_pos
#check @CHSH.Trip.W.prior_id
#check @CHSH.Trip.W.prior_other
#check @CHSH.Trip.W.prior_range
#check @CHSH.Trip.W.prior_choice
#check @CHSH.Trip.W.prior_opt
#check @CHSH.Trip.W.eliminate_prior
#check @CHSH.Trip.W.two_equations
#check @CHSH.Trip.W.split_perturb
#check @CHSH.Trip.W.cancellation
#check @CHSH.Trip.W.two_priors
#check @CHSH.Trip.Path.Flip.symm
#check @CHSH.Trip.Path.perpendicular
#check @CHSH.Trip.Path.two_term
#check @CHSH.Trip.Path.three_term
#check @CHSH.Trip.Path.Law.reverse
#check @CHSH.Trip.Path.Law.ordered
#check @CHSH.Trip.Path.Law.cancel
#check @CHSH.Trip.Path.Law.ball_support
#check @CHSH.Trip.Path.Law.ball
#check @CHSH.Trip.Path.Law.support
#check @CHSH.Trip.Path.Law.vertex
#check @CHSH.Trip.W.Game.flip
#check @CHSH.Trip.W.Game.axial_vertex
#check @CHSH.Trip.W.sorted
#check @CHSH.Trip.W.sort_bound
#check @CHSH.Trip.W.blend_law
#check @CHSH.Trip.W.MinAt.necessary
#check @CHSH.Trip.W.axis_mass
#check @CHSH.Trip.W.Game.axial_upper
#check @CHSH.Trip.W.axial_iff
#check @CHSH.Trip.W.common_of_average
#check @CHSH.Trip.W.Game.value_average
#check @CHSH.Trip.W.Game.average_at
#check @CHSH.Trip.W.convert_average
#check @CHSH.Trip.W.of_both
#check @CHSH.Trip.W.profile_iff
#check @CHSH.Trip.W.compression
#check @CHSH.Trip.W.Coherent.evaluate
#check @CHSH.Trip.W.Coherent.power_range
#check @CHSH.Trip.W.Coherent.ket_norm
#check @CHSH.Trip.W.Coherent.ket_left
#check @CHSH.Trip.W.Coherent.ket_right
#check @CHSH.Trip.W.Coherent.norm_pos
#check @CHSH.Trip.W.Coherent.unit
#check @CHSH.Trip.W.Coherent.play_left
#check @CHSH.Trip.W.Coherent.play_right
#check @CHSH.Trip.W.Coherent.difference
#check @CHSH.Trip.W.Coherent.lower_pair
#check @CHSH.Trip.W.Coherent.translate
#check @CHSH.Trip.W.Coherent.realize
#check @CHSH.Trip.W.Coherent.extract
#check @CHSH.Trip.W.Coherent.unflagged
#check @CHSH.Trip.W.Coherent.single_iff

#print axioms CHSH.Parabola.Witness.sum
#print axioms CHSH.Parabola.above_convex
#print axioms CHSH.Parabola.Tests.disjoint
#print axioms CHSH.Parabola.Tests.exists_witness
#print axioms CHSH.Parabola.criterion
#print axioms CHSH.Trip.Bounded.nonneg
#print axioms CHSH.Trip.Bounded.le
#print axioms CHSH.Trip.add_apply
#print axioms CHSH.Trip.score
#print axioms CHSH.Trip.box
#print axioms CHSH.Trip.compact
#print axioms CHSH.Trip.homogeneous
#print axioms CHSH.Trip.add_symm
#print axioms CHSH.Trip.norm_D
#print axioms CHSH.Trip.perturb
#print axioms CHSH.Trip.tangent
#print axioms CHSH.Trip.floor_le
#print axioms CHSH.Trip.floor_linear
#print axioms CHSH.Trip.floor_end
#print axioms CHSH.Trip.scaled_loss
#print axioms CHSH.Trip.price
#print axioms CHSH.Trip.price_eq
#print axioms CHSH.Trip.contact
#print axioms CHSH.Trip.Certificate.terminal
#print axioms CHSH.Trip.Certificate.upper
#print axioms CHSH.Trip.Certificate.minimum
#print axioms CHSH.Trip.Certificate.result
#print axioms CHSH.Trip.total_apply
#print axioms CHSH.Trip.total_score
#print axioms CHSH.Trip.variance
#print axioms CHSH.Trip.total_bounded
#print axioms CHSH.Trip.variance_errors
#print axioms CHSH.Trip.matched_sq
#print axioms CHSH.Trip.of_comparison
#print axioms CHSH.Trip.Effect.nonneg
#print axioms CHSH.Trip.Effect.le
#print axioms CHSH.Trip.Effect.decrease
#print axioms CHSH.Trip.Effect.joint_nonneg
#print axioms CHSH.Trip.error_apply
#print axioms CHSH.Trip.error_value
#print axioms CHSH.Trip.error_effect
#print axioms CHSH.Trip.error_commute
#print axioms CHSH.Trip.error_product
#print axioms CHSH.Trip.error_pair
#print axioms CHSH.Trip.errors_apply
#print axioms CHSH.Trip.errors_score
#print axioms CHSH.Trip.errors_diag
#print axioms CHSH.Trip.errors_mix
#print axioms CHSH.Trip.compare_scalar
#print axioms CHSH.Trip.overlap_certificate
#print axioms CHSH.Trip.overlap_bound
#print axioms CHSH.Trip.budget_errors
#print axioms CHSH.Trip.two_tests
#print axioms CHSH.Trip.budget_certificate
#print axioms CHSH.Trip.budget_bound
#print axioms CHSH.Trip.projection
#print axioms CHSH.Trip.mass_scaled
#print axioms CHSH.Trip.frame_weights
#print axioms CHSH.Trip.frame_total
#print axioms CHSH.Trip.frame_budget
#print axioms CHSH.Trip.frame_score
#print axioms CHSH.Trip.frame_certificate
#print axioms CHSH.Trip.floor_zero
#print axioms CHSH.Trip.frame_bound
#print axioms CHSH.Trip.rad_sq
#print axioms CHSH.Trip.rad_eq
#print axioms CHSH.Trip.slope
#print axioms CHSH.Trip.supporting
#print axioms CHSH.Trip.win_bound
#print axioms CHSH.Trip.frame_win
#print axioms CHSH.Trip.pauli_win
#print axioms CHSH.Trip.W.dot_vec
#print axioms CHSH.Trip.W.imag_apply
#print axioms CHSH.Trip.W.base
#print axioms CHSH.Trip.W.Imag.lifted
#print axioms CHSH.Trip.W.sigma_apply
#print axioms CHSH.Trip.W.Imag.symm
#print axioms CHSH.Trip.W.Imag.anti
#print axioms CHSH.Trip.W.Imag.obs
#print axioms CHSH.Trip.W.sigma_comm
#print axioms CHSH.Trip.W.phase
#print axioms CHSH.Trip.W.obs_neg
#print axioms CHSH.Trip.W.pair_law
#print axioms CHSH.Trip.W.raw_norm
#print axioms CHSH.Trip.W.raw_left
#print axioms CHSH.Trip.W.raw_right
#print axioms CHSH.Trip.W.psi_unit
#print axioms CHSH.Trip.W.psi_left
#print axioms CHSH.Trip.W.psi_right
#print axioms CHSH.Trip.W.choose
#print axioms CHSH.Trip.W.Choice.gain_pos
#print axioms CHSH.Trip.W.Choice.hit
#print axioms CHSH.Trip.W.opt_le
#print axioms CHSH.Trip.W.Choice.diff
#print axioms CHSH.Trip.W.Choice.exact
#print axioms CHSH.Trip.W.every_direction
#print axioms CHSH.Trip.W.Law.constant
#print axioms CHSH.Trip.W.Law.perturbation
#print axioms CHSH.Trip.W.Law.improve
#print axioms CHSH.Trip.W.Law.move
#print axioms CHSH.Trip.W.E_add
#print axioms CHSH.Trip.W.E_sub
#print axioms CHSH.Trip.W.E_neg
#print axioms CHSH.Trip.W.E_l
#print axioms CHSH.Trip.W.E_r
#print axioms CHSH.Trip.W.E_div
#print axioms CHSH.Trip.W.E_const
#print axioms CHSH.Trip.W.E_congr
#print axioms CHSH.Trip.W.E_support
#print axioms CHSH.Trip.W.E_mono
#print axioms CHSH.Trip.W.E_nn
#print axioms CHSH.Trip.W.E_eq_zero
#print axioms CHSH.Trip.W.E_swap
#print axioms CHSH.Trip.W.EE_mono
#print axioms CHSH.Trip.W.EV_left
#print axioms CHSH.Trip.W.EV_right
#print axioms CHSH.Trip.W.EV_bound
#print axioms CHSH.Trip.W.Projection.move
#print axioms CHSH.Trip.W.Projection.idem
#print axioms CHSH.Trip.W.Projection.residual
#print axioms CHSH.Trip.W.Projection.inner_residual
#print axioms CHSH.Trip.W.Projection.extend
#print axioms CHSH.Trip.W.project
#print axioms CHSH.Trip.W.SpaceProj.paired
#print axioms CHSH.Trip.W.SpaceProj.norm_id
#print axioms CHSH.Trip.W.SpaceProj.cost
#print axioms CHSH.Trip.W.SpaceProj.fee
#print axioms CHSH.Trip.W.hSq_nn
#print axioms CHSH.Trip.W.equal_energy
#print axioms CHSH.Trip.W.of_flat
#print axioms CHSH.Trip.W.Isotropic.polar
#print axioms CHSH.Trip.W.upper
#print axioms CHSH.Trip.W.build_value
#print axioms CHSH.Trip.W.baseline
#print axioms CHSH.Trip.W.strict
#print axioms CHSH.Trip.W.finite_test
#print axioms CHSH.Trip.W.classification
#print axioms CHSH.Trip.W.gap_row
#print axioms CHSH.Trip.W.combined_error
#print axioms CHSH.Trip.W.Game.ref_sq
#print axioms CHSH.Trip.W.Game.ref_iso
#print axioms CHSH.Trip.W.Game.ref_norm
#print axioms CHSH.Trip.W.Game.both_bound
#print axioms CHSH.Trip.W.Game.rGap_pos
#print axioms CHSH.Trip.W.Game.rGap_sq
#print axioms CHSH.Trip.W.Game.vecGap_bound
#print axioms CHSH.Trip.W.Game.rGap_expand
#print axioms CHSH.Trip.W.Game.left_res
#print axioms CHSH.Trip.W.Game.right_res
#print axioms CHSH.Trip.W.Game.mix_le
#print axioms CHSH.Trip.W.Game.diag
#print axioms CHSH.Trip.W.unit_dot
#print axioms CHSH.Trip.W.Game.norm_actor
#print axioms CHSH.Trip.W.Game.gram
#print axioms CHSH.Trip.W.Game.local_forced
#print axioms CHSH.Trip.W.Game.mixed_identity
#print axioms CHSH.Trip.W.Game.balance_bound
#print axioms CHSH.Trip.W.Game.near_diag
#print axioms CHSH.Trip.W.Game.near
#print axioms CHSH.Trip.W.form_id
#print axioms CHSH.Trip.W.left_expand
#print axioms CHSH.Trip.W.Projection.swap
#print axioms CHSH.Trip.W.Projection.swapD
#print axioms CHSH.Trip.W.Projection.absorb
#print axioms CHSH.Trip.W.Projection.sq
#print axioms CHSH.Trip.W.Projection.residual_sq
#print axioms CHSH.Trip.W.Projection.bounds
#print axioms CHSH.Trip.W.Projection.vanish
#print axioms CHSH.Trip.W.Projection.diff
#print axioms CHSH.Trip.W.Projection.cross_le
#print axioms CHSH.Trip.W.Game.gram_mul
#print axioms CHSH.Trip.W.Game.vanish
#print axioms CHSH.Trip.W.Game.complement
#print axioms CHSH.Trip.W.rate_four
#print axioms CHSH.Trip.W.young_one
#print axioms CHSH.Trip.W.young_pair
#print axioms CHSH.Trip.W.Game.symm_sum
#print axioms CHSH.Trip.W.Game.rho_le
#print axioms CHSH.Trip.W.Game.price
#print axioms CHSH.Trip.W.Game.energy
#print axioms CHSH.Trip.W.weights
#print axioms CHSH.Trip.W.Game.boundedM
#print axioms CHSH.Trip.W.Game.boundedN
#print axioms CHSH.Trip.W.Game.total_eq
#print axioms CHSH.Trip.W.Game.applyM
#print axioms CHSH.Trip.W.Game.applyN
#print axioms CHSH.Trip.W.Game.mix_resp
#print axioms CHSH.Trip.W.Game.average_eq
#print axioms CHSH.Trip.W.Game.average_norm
#print axioms CHSH.Trip.W.Game.joint_bound
#print axioms CHSH.Trip.W.Game.gap_identity
#print axioms CHSH.Trip.W.Game.pair_account
#print axioms CHSH.Trip.W.Game.gap_account
#print axioms CHSH.Trip.Block.shift
#print axioms CHSH.Trip.Block.energy_bound
#print axioms CHSH.Trip.Block.scalar_charge
#print axioms CHSH.Trip.Block.charge_bound
#print axioms CHSH.Trip.Block.polar_identity
#print axioms CHSH.Trip.Block.equality
#print axioms CHSH.Trip.Block.energy_nn
#print axioms CHSH.Trip.Block.charge_nn
#print axioms CHSH.Trip.Block.support
#print axioms CHSH.Trip.W.E_interchange
#print axioms CHSH.Trip.W.action_flip
#print axioms CHSH.Trip.W.action_absorb
#print axioms CHSH.Trip.W.action_bound
#print axioms CHSH.Trip.W.t_proj
#print axioms CHSH.Trip.W.Game.reconstructA
#print axioms CHSH.Trip.W.Game.agg
#print axioms CHSH.Trip.W.Game.agg_symm
#print axioms CHSH.Trip.W.Game.agg_spin
#print axioms CHSH.Trip.W.Game.polar_cross
#print axioms CHSH.Trip.W.Game.paired_laws
#print axioms CHSH.Trip.W.block_form
#print axioms CHSH.Trip.W.Game.operator_block
#print axioms CHSH.Trip.W.accounting
#print axioms CHSH.Trip.W.Game.joint_nn
#print axioms CHSH.Trip.W.Game.gap_nn
#print axioms CHSH.Trip.W.Game.penalty
#print axioms CHSH.Trip.W.Game.mixed
#print axioms CHSH.Trip.W.slopeCost_bound
#print axioms CHSH.Trip.W.shift_account
#print axioms CHSH.Trip.W.shifted_contact
#print axioms CHSH.Trip.W.Envelope.boundary
#print axioms CHSH.Trip.W.Envelope.result
#print axioms CHSH.Trip.W.Game.envelope
#print axioms CHSH.Trip.W.Game.value_loss
#print axioms CHSH.Trip.W.Game.stability
#print axioms CHSH.Trip.W.feature_eval
#print axioms CHSH.Trip.W.turn_pair
#print axioms CHSH.Trip.W.turn_entry
#print axioms CHSH.Trip.W.axes_gram
#print axioms CHSH.Trip.W.dot_five
#print axioms CHSH.Trip.W.entries
#print axioms CHSH.Trip.W.coef_id
#print axioms CHSH.Trip.W.coef_bounds
#print axioms CHSH.Trip.W.EV_apply
#print axioms CHSH.Trip.W.coef_mean
#print axioms CHSH.Trip.W.moment_features
#print axioms CHSH.Trip.W.upper_features
#print axioms CHSH.Trip.W.drift_features
#print axioms CHSH.Trip.W.detector
#print axioms CHSH.Trip.W.Choice.gain_sq
#print axioms CHSH.Trip.W.spread_le
#print axioms CHSH.Trip.W.drift_le
#print axioms CHSH.Trip.W.reach
#print axioms CHSH.Trip.W.lower
#print axioms CHSH.Trip.W.order
#print axioms CHSH.Trip.W.act_obs
#print axioms CHSH.Trip.W.act_comm
#print axioms CHSH.Trip.W.act_pair
#print axioms CHSH.Trip.W.pair_plan
#print axioms CHSH.Trip.W.cost_pos
#print axioms CHSH.Trip.W.feature_dot
#print axioms CHSH.Trip.W.vector_norm
#print axioms CHSH.Trip.W.device_unit
#print axioms CHSH.Trip.W.left0_id
#print axioms CHSH.Trip.W.right0_id
#print axioms CHSH.Trip.W.readout
#print axioms CHSH.Trip.W.supply
#print axioms CHSH.Trip.W.Choice.interior
#print axioms CHSH.Trip.W.Choice.baseline_value
#print axioms CHSH.Trip.W.Meets.gain
#print axioms CHSH.Trip.W.scale_lemma
#print axioms CHSH.Trip.W.realizes
#print axioms CHSH.Trip.W.lower_loss
#print axioms CHSH.Trip.W.block_loss
#print axioms CHSH.Trip.W.block_max
#print axioms CHSH.Trip.W.Game.split_upper
#print axioms CHSH.Trip.W.split_baseline
#print axioms CHSH.Trip.W.denom_pos
#print axioms CHSH.Trip.W.prior_id
#print axioms CHSH.Trip.W.prior_other
#print axioms CHSH.Trip.W.prior_range
#print axioms CHSH.Trip.W.prior_choice
#print axioms CHSH.Trip.W.prior_opt
#print axioms CHSH.Trip.W.eliminate_prior
#print axioms CHSH.Trip.W.two_equations
#print axioms CHSH.Trip.W.split_perturb
#print axioms CHSH.Trip.W.cancellation
#print axioms CHSH.Trip.W.two_priors
#print axioms CHSH.Trip.Path.Flip.symm
#print axioms CHSH.Trip.Path.perpendicular
#print axioms CHSH.Trip.Path.two_term
#print axioms CHSH.Trip.Path.three_term
#print axioms CHSH.Trip.Path.Law.reverse
#print axioms CHSH.Trip.Path.Law.ordered
#print axioms CHSH.Trip.Path.Law.cancel
#print axioms CHSH.Trip.Path.Law.ball_support
#print axioms CHSH.Trip.Path.Law.ball
#print axioms CHSH.Trip.Path.Law.support
#print axioms CHSH.Trip.Path.Law.vertex
#print axioms CHSH.Trip.W.Game.flip
#print axioms CHSH.Trip.W.Game.axial_vertex
#print axioms CHSH.Trip.W.sorted
#print axioms CHSH.Trip.W.sort_bound
#print axioms CHSH.Trip.W.blend_law
#print axioms CHSH.Trip.W.MinAt.necessary
#print axioms CHSH.Trip.W.axis_mass
#print axioms CHSH.Trip.W.Game.axial_upper
#print axioms CHSH.Trip.W.axial_iff
#print axioms CHSH.Trip.W.common_of_average
#print axioms CHSH.Trip.W.Game.value_average
#print axioms CHSH.Trip.W.Game.average_at
#print axioms CHSH.Trip.W.convert_average
#print axioms CHSH.Trip.W.of_both
#print axioms CHSH.Trip.W.profile_iff
#print axioms CHSH.Trip.W.compression
#print axioms CHSH.Trip.W.Coherent.evaluate
#print axioms CHSH.Trip.W.Coherent.power_range
#print axioms CHSH.Trip.W.Coherent.ket_norm
#print axioms CHSH.Trip.W.Coherent.ket_left
#print axioms CHSH.Trip.W.Coherent.ket_right
#print axioms CHSH.Trip.W.Coherent.norm_pos
#print axioms CHSH.Trip.W.Coherent.unit
#print axioms CHSH.Trip.W.Coherent.play_left
#print axioms CHSH.Trip.W.Coherent.play_right
#print axioms CHSH.Trip.W.Coherent.difference
#print axioms CHSH.Trip.W.Coherent.lower_pair
#print axioms CHSH.Trip.W.Coherent.translate
#print axioms CHSH.Trip.W.Coherent.realize
#print axioms CHSH.Trip.W.Coherent.extract
#print axioms CHSH.Trip.W.Coherent.unflagged
#print axioms CHSH.Trip.W.Coherent.single_iff
