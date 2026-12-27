import LeanSmallProblems.CHSH.CenteredScores
import LeanSmallProblems.CHSH.CenteredIntervals
import LeanSmallProblems.CHSH.CenteredReadouts
import LeanSmallProblems.CHSH.CenteredActive
import LeanSmallProblems.CHSH.CenteredRecovery
import LeanSmallProblems.CHSH.CenteredForce
import LeanSmallProblems.CHSH.CenteredSpectral
import LeanSmallProblems.CHSH.CenteredSquare
import LeanSmallProblems.CHSH.CenteredCoordinates
import LeanSmallProblems.CHSH.CenteredSlice
import LeanSmallProblems.CHSH.CenteredAngle
import LeanSmallProblems.CHSH.CenteredCost
import LeanSmallProblems.CHSH.CenteredGram
import LeanSmallProblems.CHSH.CenteredLift
import LeanSmallProblems.CHSH.CenteredMeasure
import LeanSmallProblems.CHSH.CenteredFrames
import LeanSmallProblems.CHSH.CenteredPure
import LeanSmallProblems.CHSH.CenteredTwo
import LeanSmallProblems.CHSH.CenteredRays
import LeanSmallProblems.CHSH.CenteredAnswers
import LeanSmallProblems.CHSH.CenteredTotals
import LeanSmallProblems.CHSH.CenteredSlots
import LeanSmallProblems.CHSH.CenteredSignal
import LeanSmallProblems.CHSH.CenteredInverse
import LeanSmallProblems.CHSH.CenteredClassification
import LeanSmallProblems.CHSH.CenteredFour

/- Statement audit. Show the model, then all public theorem types and axiom dependencies. -/
set_option format.width 110
set_option pp.universes true
#print CHSH.Centered.Column
#print CHSH.Centered.Column.Valid
#print CHSH.Centered.profile
#print CHSH.Centered.Probe
#print CHSH.Centered.Strategy
#print CHSH.Centered.Column.Active
#print CHSH.Centered.Edge
#print CHSH.Centered.Axis
#print CHSH.Centered.point
#print CHSH.Centered.Square
#print CHSH.Centered.cost
#print CHSH.Centered.Covers
#print CHSH.Centered.reservoir
#print CHSH.Centered.Demand
#print CHSH.Centered.Demand.angle
#print CHSH.Centered.Demand.need
#print CHSH.Centered.Strategy.Fits
#print CHSH.Centered.Strategy.Calibrates
#print CHSH.Centered.angles
#print CHSH.Centered.totalCost
#print CHSH.Centered.Allocation
#print CHSH.Centered.Frames
#print CHSH.Centered.Frames.U
#print CHSH.Centered.Tilt
#print CHSH.Centered.Band
#print CHSH.Centered.Band.Pinned
set_option pp.universes false

#check @CHSH.Centered.Column.valid_zero
#check @CHSH.Centered.Column.Valid.nonneg
#check @CHSH.Centered.Column.Valid.bound
#check @CHSH.Centered.Column.Valid.merge
#check @CHSH.Centered.Column.Valid.scale
#check @CHSH.Centered.Column.Valid.off
#check @CHSH.Centered.Column.Valid.zero_z
#check @CHSH.Centered.Column.aux_slack
#check @CHSH.Centered.Column.Valid.flip
#check @CHSH.Centered.Column.score_scale
#check @CHSH.Centered.Column.score_zero
#check @CHSH.Centered.diff_bound
#check @CHSH.Centered.half_pin
#check @CHSH.Centered.paired_pin
#check @CHSH.Centered.Column.Valid.cut
#check @CHSH.Centered.Column.Valid.width
#check @CHSH.Centered.Column.Valid.width_nonneg
#check @CHSH.Centered.Column.Valid.pin
#check @CHSH.Centered.aggregate_pin
#check @CHSH.Centered.normalized_pin
#check @CHSH.Centered.Probe.cross
#check @CHSH.Centered.Probe.squares
#check @CHSH.Centered.Probe.mass
#check @CHSH.Centered.Probe.expect
#check @CHSH.Centered.Probe.read_valid
#check @CHSH.Centered.Probe.total_defect
#check @CHSH.Centered.Strategy.valid
#check @CHSH.Centered.Strategy.norm_id
#check @CHSH.Centered.Strategy.mass
#check @CHSH.Centered.Strategy.common
#check @CHSH.Centered.Strategy.pin
#check @CHSH.Centered.Column.Valid.neutral
#check @CHSH.Centered.Column.Valid.exists_width
#check @CHSH.Centered.Column.score_eq
#check @CHSH.Centered.Column.Valid.flip_score
#check @CHSH.Centered.profile_eq
#check @CHSH.Centered.calibration
#check @CHSH.Centered.calibrated_profile
#check @CHSH.Centered.Column.inner_flip
#check @CHSH.Centered.Column.active_flip
#check @CHSH.Centered.Column.curve_eq
#check @CHSH.Centered.Column.curve_nonneg
#check @CHSH.Centered.Column.InnerRow.curve_zero
#check @CHSH.Centered.Column.active_small
#check @CHSH.Centered.Column.singleton
#check @CHSH.Centered.Column.compl_singleton
#check @CHSH.Centered.Column.InnerRow.single
#check @CHSH.Centered.flat_below
#check @CHSH.Centered.flat_above
#check @CHSH.Centered.active_mem
#check @CHSH.Centered.active_sum
#check @CHSH.Centered.recover
#check @CHSH.Centered.Edge.valid
#check @CHSH.Centered.Probe.K_apply
#check @CHSH.Centered.Probe.K_symm
#check @CHSH.Centered.Probe.K_commP
#check @CHSH.Centered.Probe.K_commF
#check @CHSH.Centered.Probe.eig_orth
#check @CHSH.Centered.Probe.eigenvalue
#check @CHSH.Centered.Probe.force
#check @CHSH.Centered.Probe.forced_eigenvalue
#check @CHSH.Centered.Probe.level_iff
#check @CHSH.Centered.Probe.slice_eig
#check @CHSH.Centered.Probe.slice_of
#check @CHSH.Centered.Probe.slice_away
#check @CHSH.Centered.Probe.slice_comm
#check @CHSH.Centered.Probe.slice_P
#check @CHSH.Centered.Probe.slice_F
#check @CHSH.Centered.Probe.slice_sum
#check @CHSH.Centered.Strategy.commK
#check @CHSH.Centered.Strategy.commSlice
#check @CHSH.Centered.Square.nonneg
#check @CHSH.Centered.Square.add
#check @CHSH.Centered.square_zero
#check @CHSH.Centered.square_sum
#check @CHSH.Centered.corners_iff
#check @CHSH.Centered.peak_le
#check @CHSH.Centered.peak_nonneg
#check @CHSH.Centered.le_peak
#check @CHSH.Centered.cost_nonneg
#check @CHSH.Centered.Covers.lower
#check @CHSH.Centered.reservoir_covers
#check @CHSH.Centered.cost_iff
#check @CHSH.Centered.ray_smul
#check @CHSH.Centered.ray_sum
#check @CHSH.Centered.coords_smul
#check @CHSH.Centered.coords_zero
#check @CHSH.Centered.neutral_coords
#check @CHSH.Centered.coords_sum
#check @CHSH.Centered.Probe.expectQ
#check @CHSH.Centered.Probe.rest
#check @CHSH.Centered.Probe.off
#check @CHSH.Centered.Probe.pythag
#check @CHSH.Centered.Probe.first_mass
#check @CHSH.Centered.Probe.second_mass
#check @CHSH.Centered.Probe.all_coords
#check @CHSH.Centered.Probe.neutral_type
#check @CHSH.Centered.Probe.sum_piece
#check @CHSH.Centered.Probe.neutral_piece
#check @CHSH.Centered.Strategy.common_piece
#check @CHSH.Centered.Strategy.fit_profile
#check @CHSH.Centered.Strategy.base_square
#check @CHSH.Centered.Strategy.active_piece
#check @CHSH.Centered.Strategy.remainder_square
#check @CHSH.Centered.mem_angles
#check @CHSH.Centered.angles_range
#check @CHSH.Centered.cost_allocation
#check @CHSH.Centered.Strategy.allocation
#check @CHSH.Centered.Strategy.necessary
#check @CHSH.Centered.rotate_on
#check @CHSH.Centered.rotate
#check @CHSH.Centered.Bundle.act_apply
#check @CHSH.Centered.Bundle.symm
#check @CHSH.Centered.Bundle.norm_sq
#check @CHSH.Centered.Bundle.direct_read
#check @CHSH.Centered.Bundle.col_ext
#check @CHSH.Centered.Bundle.inner_col
#check @CHSH.Centered.Bundle.col_lift
#check @CHSH.Centered.Bundle.cancel
#check @CHSH.Centered.Bundle.preserve
#check @CHSH.Centered.Bundle.expand
#check @CHSH.Centered.Bundle.lift_sum
#check @CHSH.Centered.Bundle.lift_comm
#check @CHSH.Centered.Bundle.keep_apply
#check @CHSH.Centered.Bundle.measure_apply
#check @CHSH.Centered.Bundle.measure_idem
#check @CHSH.Centered.Bundle.measure_symm
#check @CHSH.Centered.Bundle.measure_sum
#check @CHSH.Centered.Bundle.measure_comm
#check @CHSH.Centered.Bundle.read_lift
#check @CHSH.Centered.Bundle.read_measure
#check @CHSH.Centered.Frames.lift_ref
#check @CHSH.Centered.Frames.symmetric
#check @CHSH.Centered.Frames.projective
#check @CHSH.Centered.Frames.observed
#check @CHSH.Centered.identity_label
#check @CHSH.Centered.Pure.select_apply
#check @CHSH.Centered.Pure.axis_apply
#check @CHSH.Centered.Pure.plus
#check @CHSH.Centered.Pure.weight
#check @CHSH.Centered.Pure.entry
#check @CHSH.Centered.high
#check @CHSH.Centered.low
#check @CHSH.Centered.dot
#check @CHSH.Centered.Tilt.unit
#check @CHSH.Centered.Tilt.normal
#check @CHSH.Centered.Tilt.mass
#check @CHSH.Centered.Tilt.cross
#check @CHSH.Centered.Tilt.diag
#check @CHSH.Centered.Tilt.trace
#check @CHSH.Centered.Tilt.cross_sum
#check @CHSH.Centered.Tilt.gram
#check @CHSH.Centered.Tilt.dot_star
#check @CHSH.Centered.Tilt.norm_star
#check @CHSH.Centered.Tilt.value_star
#check @CHSH.Centered.Tilt.dot_pos
#check @CHSH.Centered.Tilt.dot_neg
#check @CHSH.Centered.Tilt.mass_pos
#check @CHSH.Centered.Tilt.mass_neg
#check @CHSH.Centered.Tilt.four
#check @CHSH.Centered.Tilt.zero
#check @CHSH.Centered.Clear.inactive
#check @CHSH.Centered.Clear.whole
#check @CHSH.Centered.answer_count
#check @CHSH.Centered.Tilt.weight
#check @CHSH.Centered.Tilt.other
#check @CHSH.Centered.Tilt.clear
#check @CHSH.Centered.Tilt.neutral_sum
#check @CHSH.Centered.Demand.mass_eq
#check @CHSH.Centered.Demand.coeff
#check @CHSH.Centered.Demand.first
#check @CHSH.Centered.Demand.second
#check @CHSH.Centered.Demand.sign
#check @CHSH.Centered.Demand.neg
#check @CHSH.Centered.Demand.norm
#check @CHSH.Centered.Demand.vol_nonneg
#check @CHSH.Centered.Demand.need_ray
#check @CHSH.Centered.Slot.away
#check @CHSH.Centered.Slot.sum
#check @CHSH.Centered.Slot.dispatch
#check @CHSH.Centered.Slot.cost_sum
#check @CHSH.Centered.Slot.enough
#check @CHSH.Centered.Slot.signal_value
#check @CHSH.Centered.Slot.mass
#check @CHSH.Centered.Slot.sign
#check @CHSH.Centered.Slot.tail
#check @CHSH.Centered.Slot.combined_mass
#check @CHSH.Centered.Slot.combined_plus
#check @CHSH.Centered.Slot.combined_tail
#check @CHSH.Centered.Slot.exact_column
#check @CHSH.Centered.Slot.assemble
#check @CHSH.Centered.calibrated_of_zero
#check @CHSH.Centered.inverse
#check @CHSH.Centered.framed_joint
#check @CHSH.Centered.slots_count
#check @CHSH.Centered.bundle_dimension
#check @CHSH.Centered.room_dimension
#check @CHSH.Centered.classification
#check @CHSH.Centered.frame_iff
#check @CHSH.Centered.Strategy.compress
#check @CHSH.Centered.Band.fromRow_pinned
#check @CHSH.Centered.Band.Pinned.singleton
#check @CHSH.Centered.Band.touching
#check @CHSH.Centered.Band.pair_le
#check @CHSH.Centered.Band.middle_width
#check @CHSH.Centered.Band.gap_le_sq
#check @CHSH.Centered.Band.small_middle
#check @CHSH.Centered.Band.five_distances
#check @CHSH.Centered.Band.four_impossible

#print axioms CHSH.Centered.Column.valid_zero
#print axioms CHSH.Centered.Column.Valid.nonneg
#print axioms CHSH.Centered.Column.Valid.bound
#print axioms CHSH.Centered.Column.Valid.merge
#print axioms CHSH.Centered.Column.Valid.scale
#print axioms CHSH.Centered.Column.Valid.off
#print axioms CHSH.Centered.Column.Valid.zero_z
#print axioms CHSH.Centered.Column.aux_slack
#print axioms CHSH.Centered.Column.Valid.flip
#print axioms CHSH.Centered.Column.score_scale
#print axioms CHSH.Centered.Column.score_zero
#print axioms CHSH.Centered.diff_bound
#print axioms CHSH.Centered.half_pin
#print axioms CHSH.Centered.paired_pin
#print axioms CHSH.Centered.Column.Valid.cut
#print axioms CHSH.Centered.Column.Valid.width
#print axioms CHSH.Centered.Column.Valid.width_nonneg
#print axioms CHSH.Centered.Column.Valid.pin
#print axioms CHSH.Centered.aggregate_pin
#print axioms CHSH.Centered.normalized_pin
#print axioms CHSH.Centered.Probe.cross
#print axioms CHSH.Centered.Probe.squares
#print axioms CHSH.Centered.Probe.mass
#print axioms CHSH.Centered.Probe.expect
#print axioms CHSH.Centered.Probe.read_valid
#print axioms CHSH.Centered.Probe.total_defect
#print axioms CHSH.Centered.Strategy.valid
#print axioms CHSH.Centered.Strategy.norm_id
#print axioms CHSH.Centered.Strategy.mass
#print axioms CHSH.Centered.Strategy.common
#print axioms CHSH.Centered.Strategy.pin
#print axioms CHSH.Centered.Column.Valid.neutral
#print axioms CHSH.Centered.Column.Valid.exists_width
#print axioms CHSH.Centered.Column.score_eq
#print axioms CHSH.Centered.Column.Valid.flip_score
#print axioms CHSH.Centered.profile_eq
#print axioms CHSH.Centered.calibration
#print axioms CHSH.Centered.calibrated_profile
#print axioms CHSH.Centered.Column.inner_flip
#print axioms CHSH.Centered.Column.active_flip
#print axioms CHSH.Centered.Column.curve_eq
#print axioms CHSH.Centered.Column.curve_nonneg
#print axioms CHSH.Centered.Column.InnerRow.curve_zero
#print axioms CHSH.Centered.Column.active_small
#print axioms CHSH.Centered.Column.singleton
#print axioms CHSH.Centered.Column.compl_singleton
#print axioms CHSH.Centered.Column.InnerRow.single
#print axioms CHSH.Centered.flat_below
#print axioms CHSH.Centered.flat_above
#print axioms CHSH.Centered.active_mem
#print axioms CHSH.Centered.active_sum
#print axioms CHSH.Centered.recover
#print axioms CHSH.Centered.Edge.valid
#print axioms CHSH.Centered.Probe.K_apply
#print axioms CHSH.Centered.Probe.K_symm
#print axioms CHSH.Centered.Probe.K_commP
#print axioms CHSH.Centered.Probe.K_commF
#print axioms CHSH.Centered.Probe.eig_orth
#print axioms CHSH.Centered.Probe.eigenvalue
#print axioms CHSH.Centered.Probe.force
#print axioms CHSH.Centered.Probe.forced_eigenvalue
#print axioms CHSH.Centered.Probe.level_iff
#print axioms CHSH.Centered.Probe.slice_eig
#print axioms CHSH.Centered.Probe.slice_of
#print axioms CHSH.Centered.Probe.slice_away
#print axioms CHSH.Centered.Probe.slice_comm
#print axioms CHSH.Centered.Probe.slice_P
#print axioms CHSH.Centered.Probe.slice_F
#print axioms CHSH.Centered.Probe.slice_sum
#print axioms CHSH.Centered.Strategy.commK
#print axioms CHSH.Centered.Strategy.commSlice
#print axioms CHSH.Centered.Square.nonneg
#print axioms CHSH.Centered.Square.add
#print axioms CHSH.Centered.square_zero
#print axioms CHSH.Centered.square_sum
#print axioms CHSH.Centered.corners_iff
#print axioms CHSH.Centered.peak_le
#print axioms CHSH.Centered.peak_nonneg
#print axioms CHSH.Centered.le_peak
#print axioms CHSH.Centered.cost_nonneg
#print axioms CHSH.Centered.Covers.lower
#print axioms CHSH.Centered.reservoir_covers
#print axioms CHSH.Centered.cost_iff
#print axioms CHSH.Centered.ray_smul
#print axioms CHSH.Centered.ray_sum
#print axioms CHSH.Centered.coords_smul
#print axioms CHSH.Centered.coords_zero
#print axioms CHSH.Centered.neutral_coords
#print axioms CHSH.Centered.coords_sum
#print axioms CHSH.Centered.Probe.expectQ
#print axioms CHSH.Centered.Probe.rest
#print axioms CHSH.Centered.Probe.off
#print axioms CHSH.Centered.Probe.pythag
#print axioms CHSH.Centered.Probe.first_mass
#print axioms CHSH.Centered.Probe.second_mass
#print axioms CHSH.Centered.Probe.all_coords
#print axioms CHSH.Centered.Probe.neutral_type
#print axioms CHSH.Centered.Probe.sum_piece
#print axioms CHSH.Centered.Probe.neutral_piece
#print axioms CHSH.Centered.Strategy.common_piece
#print axioms CHSH.Centered.Strategy.fit_profile
#print axioms CHSH.Centered.Strategy.base_square
#print axioms CHSH.Centered.Strategy.active_piece
#print axioms CHSH.Centered.Strategy.remainder_square
#print axioms CHSH.Centered.mem_angles
#print axioms CHSH.Centered.angles_range
#print axioms CHSH.Centered.cost_allocation
#print axioms CHSH.Centered.Strategy.allocation
#print axioms CHSH.Centered.Strategy.necessary
#print axioms CHSH.Centered.rotate_on
#print axioms CHSH.Centered.rotate
#print axioms CHSH.Centered.Bundle.act_apply
#print axioms CHSH.Centered.Bundle.symm
#print axioms CHSH.Centered.Bundle.norm_sq
#print axioms CHSH.Centered.Bundle.direct_read
#print axioms CHSH.Centered.Bundle.col_ext
#print axioms CHSH.Centered.Bundle.inner_col
#print axioms CHSH.Centered.Bundle.col_lift
#print axioms CHSH.Centered.Bundle.cancel
#print axioms CHSH.Centered.Bundle.preserve
#print axioms CHSH.Centered.Bundle.expand
#print axioms CHSH.Centered.Bundle.lift_sum
#print axioms CHSH.Centered.Bundle.lift_comm
#print axioms CHSH.Centered.Bundle.keep_apply
#print axioms CHSH.Centered.Bundle.measure_apply
#print axioms CHSH.Centered.Bundle.measure_idem
#print axioms CHSH.Centered.Bundle.measure_symm
#print axioms CHSH.Centered.Bundle.measure_sum
#print axioms CHSH.Centered.Bundle.measure_comm
#print axioms CHSH.Centered.Bundle.read_lift
#print axioms CHSH.Centered.Bundle.read_measure
#print axioms CHSH.Centered.Frames.lift_ref
#print axioms CHSH.Centered.Frames.symmetric
#print axioms CHSH.Centered.Frames.projective
#print axioms CHSH.Centered.Frames.observed
#print axioms CHSH.Centered.identity_label
#print axioms CHSH.Centered.Pure.select_apply
#print axioms CHSH.Centered.Pure.axis_apply
#print axioms CHSH.Centered.Pure.plus
#print axioms CHSH.Centered.Pure.weight
#print axioms CHSH.Centered.Pure.entry
#print axioms CHSH.Centered.high
#print axioms CHSH.Centered.low
#print axioms CHSH.Centered.dot
#print axioms CHSH.Centered.Tilt.unit
#print axioms CHSH.Centered.Tilt.normal
#print axioms CHSH.Centered.Tilt.mass
#print axioms CHSH.Centered.Tilt.cross
#print axioms CHSH.Centered.Tilt.diag
#print axioms CHSH.Centered.Tilt.trace
#print axioms CHSH.Centered.Tilt.cross_sum
#print axioms CHSH.Centered.Tilt.gram
#print axioms CHSH.Centered.Tilt.dot_star
#print axioms CHSH.Centered.Tilt.norm_star
#print axioms CHSH.Centered.Tilt.value_star
#print axioms CHSH.Centered.Tilt.dot_pos
#print axioms CHSH.Centered.Tilt.dot_neg
#print axioms CHSH.Centered.Tilt.mass_pos
#print axioms CHSH.Centered.Tilt.mass_neg
#print axioms CHSH.Centered.Tilt.four
#print axioms CHSH.Centered.Tilt.zero
#print axioms CHSH.Centered.Clear.inactive
#print axioms CHSH.Centered.Clear.whole
#print axioms CHSH.Centered.answer_count
#print axioms CHSH.Centered.Tilt.weight
#print axioms CHSH.Centered.Tilt.other
#print axioms CHSH.Centered.Tilt.clear
#print axioms CHSH.Centered.Tilt.neutral_sum
#print axioms CHSH.Centered.Demand.mass_eq
#print axioms CHSH.Centered.Demand.coeff
#print axioms CHSH.Centered.Demand.first
#print axioms CHSH.Centered.Demand.second
#print axioms CHSH.Centered.Demand.sign
#print axioms CHSH.Centered.Demand.neg
#print axioms CHSH.Centered.Demand.norm
#print axioms CHSH.Centered.Demand.vol_nonneg
#print axioms CHSH.Centered.Demand.need_ray
#print axioms CHSH.Centered.Slot.away
#print axioms CHSH.Centered.Slot.sum
#print axioms CHSH.Centered.Slot.dispatch
#print axioms CHSH.Centered.Slot.cost_sum
#print axioms CHSH.Centered.Slot.enough
#print axioms CHSH.Centered.Slot.signal_value
#print axioms CHSH.Centered.Slot.mass
#print axioms CHSH.Centered.Slot.sign
#print axioms CHSH.Centered.Slot.tail
#print axioms CHSH.Centered.Slot.combined_mass
#print axioms CHSH.Centered.Slot.combined_plus
#print axioms CHSH.Centered.Slot.combined_tail
#print axioms CHSH.Centered.Slot.exact_column
#print axioms CHSH.Centered.Slot.assemble
#print axioms CHSH.Centered.calibrated_of_zero
#print axioms CHSH.Centered.inverse
#print axioms CHSH.Centered.framed_joint
#print axioms CHSH.Centered.slots_count
#print axioms CHSH.Centered.bundle_dimension
#print axioms CHSH.Centered.room_dimension
#print axioms CHSH.Centered.classification
#print axioms CHSH.Centered.frame_iff
#print axioms CHSH.Centered.Strategy.compress
#print axioms CHSH.Centered.Band.fromRow_pinned
#print axioms CHSH.Centered.Band.Pinned.singleton
#print axioms CHSH.Centered.Band.touching
#print axioms CHSH.Centered.Band.pair_le
#print axioms CHSH.Centered.Band.middle_width
#print axioms CHSH.Centered.Band.gap_le_sq
#print axioms CHSH.Centered.Band.small_middle
#print axioms CHSH.Centered.Band.five_distances
#print axioms CHSH.Centered.Band.four_impossible
