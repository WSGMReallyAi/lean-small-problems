import LeanSmallProblems.CHSH.GapRows
import LeanSmallProblems.CHSH.GapMove
import LeanSmallProblems.CHSH.GapLocal
import LeanSmallProblems.CHSH.GapTV
import LeanSmallProblems.CHSH.GapWorst
import LeanSmallProblems.CHSH.GapEllipse
import LeanSmallProblems.CHSH.GapSource
import LeanSmallProblems.CHSH.GapQubit
import LeanSmallProblems.CHSH.GapKraus
import LeanSmallProblems.CHSH.GapRealization

/- Statement audit. Show the model, then all public theorem types and axiom dependencies. -/
set_option format.width 110
set_option pp.universes true
#print CHSH.Gap.Row
#print CHSH.Gap.tv
#print CHSH.Gap.Row.R
#print CHSH.Gap.Row.S
#print CHSH.Gap.Row.p
#print CHSH.Gap.Row.q
#print CHSH.Gap.Row.Fits
#print CHSH.Gap.Table
#print CHSH.Gap.Table.p
#print CHSH.Gap.Table.q
#print CHSH.Gap.Table.g
#print CHSH.Gap.Table.Local
#print CHSH.Gap.Table.Feasible
#print CHSH.Gap.Table.Exact
#print CHSH.Gap.Table.Test
#print CHSH.Gap.Table.thresholds
#print CHSH.Gap.Table.fixedThresholds
#print CHSH.Gap.Table.distance
#print CHSH.Gap.Table.fixedDistance
#print CHSH.Gap.Table.pairRows
#print CHSH.Gap.Oval
#print CHSH.Gap.Born.param
#print CHSH.Gap.Device.root
#print CHSH.Gap.Possible
#print CHSH.Gap.Observed
#print CHSH.Gap.Device.strategy
#print CHSH.Gap.TwoQubits
set_option pp.universes false

#check @CHSH.Gap.Row.m0
#check @CHSH.Gap.Row.p0
#check @CHSH.Gap.Row.q0
#check @CHSH.Gap.Row.low_le_high
#check @CHSH.Gap.Row.low_eq
#check @CHSH.Gap.Row.high_eq
#check @CHSH.Gap.Row.triangle
#check @CHSH.Gap.Row.outer
#check @CHSH.Gap.Row.flip_flip
#check @CHSH.Gap.Row.flip_s
#check @CHSH.Gap.Row.flip_low
#check @CHSH.Gap.Row.flip_high
#check @CHSH.Gap.Row.valid_bounds
#check @CHSH.Gap.submass
#check @CHSH.Gap.Row.fits_iff
#check @CHSH.Gap.adjust
#check @CHSH.Gap.moved
#check @CHSH.Gap.half_cell
#check @CHSH.Gap.move_tv
#check @CHSH.Gap.portion
#check @CHSH.Gap.Row.lower_move
#check @CHSH.Gap.Row.flip_tv
#check @CHSH.Gap.Row.restore
#check @CHSH.Gap.Row.flip_q
#check @CHSH.Gap.Row.variation_one
#check @CHSH.Gap.Row.p_bound
#check @CHSH.Gap.Row.q_bound
#check @CHSH.Gap.gap_le
#check @CHSH.Gap.gap_comm
#check @CHSH.Gap.gap_nonneg
#check @CHSH.Gap.Table.local_le
#check @CHSH.Gap.Table.test_of_feasible
#check @CHSH.Gap.Table.intervals
#check @CHSH.Gap.Table.exact_of_test
#check @CHSH.Gap.Table.fixed_free
#check @CHSH.Gap.Table.budgets
#check @CHSH.Gap.Table.fixed_budgets
#check @CHSH.Gap.Table.thresholds_iff
#check @CHSH.Gap.Table.fixed_eq
#check @CHSH.Gap.Table.fixed_distance
#check @CHSH.Gap.Table.g_self
#check @CHSH.Gap.Table.g_le_one
#check @CHSH.Gap.Table.small
#check @CHSH.Gap.Table.least
#check @CHSH.Gap.Table.worst
#check @CHSH.Gap.Table.restriction
#check @CHSH.Gap.Table.distance_pair
#check @CHSH.Gap.Table.by_pairs
#check @CHSH.Gap.Oval.triangle
#check @CHSH.Gap.Oval.flip
#check @CHSH.Gap.Oval.first
#check @CHSH.Gap.Oval.second
#check @CHSH.Gap.Oval.budget
#check @CHSH.Gap.Oval.ratio
#check @CHSH.Gap.Oval.normalize
#check @CHSH.Gap.Oval.drop
#check @CHSH.Gap.Oval.normalized
#check @CHSH.Gap.Oval.iff_ratios
#check @CHSH.Gap.Oval.interior
#check @CHSH.Gap.Oval.segment
#check @CHSH.Gap.Axes.second
#check @CHSH.Gap.Axes.cross
#check @CHSH.Gap.Axes.total
#check @CHSH.Gap.Axes.first_le
#check @CHSH.Gap.Axes.second_le
#check @CHSH.Gap.Axes.sos
#check @CHSH.Gap.Axes.point_bound
#check @CHSH.Gap.Born.bounds
#check @CHSH.Gap.Born.necessary
#check @CHSH.Gap.Device.sign_sq
#check @CHSH.Gap.Device.norm_bell
#check @CHSH.Gap.Device.unit_bell
#check @CHSH.Gap.Device.fair_first
#check @CHSH.Gap.Device.fair_second
#check @CHSH.Gap.Device.cross_bell
#check @CHSH.Gap.Device.test_apply
#check @CHSH.Gap.Device.test_idem
#check @CHSH.Gap.Device.test_symm
#check @CHSH.Gap.Device.opposite
#check @CHSH.Gap.Device.kappa_pos
#check @CHSH.Gap.Device.coefficients
#check @CHSH.Gap.Device.root_apply
#check @CHSH.Gap.Device.root_comm
#check @CHSH.Gap.Device.root_symm
#check @CHSH.Gap.Device.bob_square
#check @CHSH.Gap.Device.root_square
#check @CHSH.Gap.Device.inner_root
#check @CHSH.Gap.Device.complete
#check @CHSH.Gap.Device.mass
#check @CHSH.Gap.Device.prob
#check @CHSH.Gap.necessary
#check @CHSH.Gap.Device.angles
#check @CHSH.Gap.Device.symm
#check @CHSH.Gap.Device.answer
#check @CHSH.Gap.Device.recover
#check @CHSH.Gap.Device.realization
#check @CHSH.Gap.two_qubits

#print axioms CHSH.Gap.Row.m0
#print axioms CHSH.Gap.Row.p0
#print axioms CHSH.Gap.Row.q0
#print axioms CHSH.Gap.Row.low_le_high
#print axioms CHSH.Gap.Row.low_eq
#print axioms CHSH.Gap.Row.high_eq
#print axioms CHSH.Gap.Row.triangle
#print axioms CHSH.Gap.Row.outer
#print axioms CHSH.Gap.Row.flip_flip
#print axioms CHSH.Gap.Row.flip_s
#print axioms CHSH.Gap.Row.flip_low
#print axioms CHSH.Gap.Row.flip_high
#print axioms CHSH.Gap.Row.valid_bounds
#print axioms CHSH.Gap.submass
#print axioms CHSH.Gap.Row.fits_iff
#print axioms CHSH.Gap.adjust
#print axioms CHSH.Gap.moved
#print axioms CHSH.Gap.half_cell
#print axioms CHSH.Gap.move_tv
#print axioms CHSH.Gap.portion
#print axioms CHSH.Gap.Row.lower_move
#print axioms CHSH.Gap.Row.flip_tv
#print axioms CHSH.Gap.Row.restore
#print axioms CHSH.Gap.Row.flip_q
#print axioms CHSH.Gap.Row.variation_one
#print axioms CHSH.Gap.Row.p_bound
#print axioms CHSH.Gap.Row.q_bound
#print axioms CHSH.Gap.gap_le
#print axioms CHSH.Gap.gap_comm
#print axioms CHSH.Gap.gap_nonneg
#print axioms CHSH.Gap.Table.local_le
#print axioms CHSH.Gap.Table.test_of_feasible
#print axioms CHSH.Gap.Table.intervals
#print axioms CHSH.Gap.Table.exact_of_test
#print axioms CHSH.Gap.Table.fixed_free
#print axioms CHSH.Gap.Table.budgets
#print axioms CHSH.Gap.Table.fixed_budgets
#print axioms CHSH.Gap.Table.thresholds_iff
#print axioms CHSH.Gap.Table.fixed_eq
#print axioms CHSH.Gap.Table.fixed_distance
#print axioms CHSH.Gap.Table.g_self
#print axioms CHSH.Gap.Table.g_le_one
#print axioms CHSH.Gap.Table.small
#print axioms CHSH.Gap.Table.least
#print axioms CHSH.Gap.Table.worst
#print axioms CHSH.Gap.Table.restriction
#print axioms CHSH.Gap.Table.distance_pair
#print axioms CHSH.Gap.Table.by_pairs
#print axioms CHSH.Gap.Oval.triangle
#print axioms CHSH.Gap.Oval.flip
#print axioms CHSH.Gap.Oval.first
#print axioms CHSH.Gap.Oval.second
#print axioms CHSH.Gap.Oval.budget
#print axioms CHSH.Gap.Oval.ratio
#print axioms CHSH.Gap.Oval.normalize
#print axioms CHSH.Gap.Oval.drop
#print axioms CHSH.Gap.Oval.normalized
#print axioms CHSH.Gap.Oval.iff_ratios
#print axioms CHSH.Gap.Oval.interior
#print axioms CHSH.Gap.Oval.segment
#print axioms CHSH.Gap.Axes.second
#print axioms CHSH.Gap.Axes.cross
#print axioms CHSH.Gap.Axes.total
#print axioms CHSH.Gap.Axes.first_le
#print axioms CHSH.Gap.Axes.second_le
#print axioms CHSH.Gap.Axes.sos
#print axioms CHSH.Gap.Axes.point_bound
#print axioms CHSH.Gap.Born.bounds
#print axioms CHSH.Gap.Born.necessary
#print axioms CHSH.Gap.Device.sign_sq
#print axioms CHSH.Gap.Device.norm_bell
#print axioms CHSH.Gap.Device.unit_bell
#print axioms CHSH.Gap.Device.fair_first
#print axioms CHSH.Gap.Device.fair_second
#print axioms CHSH.Gap.Device.cross_bell
#print axioms CHSH.Gap.Device.test_apply
#print axioms CHSH.Gap.Device.test_idem
#print axioms CHSH.Gap.Device.test_symm
#print axioms CHSH.Gap.Device.opposite
#print axioms CHSH.Gap.Device.kappa_pos
#print axioms CHSH.Gap.Device.coefficients
#print axioms CHSH.Gap.Device.root_apply
#print axioms CHSH.Gap.Device.root_comm
#print axioms CHSH.Gap.Device.root_symm
#print axioms CHSH.Gap.Device.bob_square
#print axioms CHSH.Gap.Device.root_square
#print axioms CHSH.Gap.Device.inner_root
#print axioms CHSH.Gap.Device.complete
#print axioms CHSH.Gap.Device.mass
#print axioms CHSH.Gap.Device.prob
#print axioms CHSH.Gap.necessary
#print axioms CHSH.Gap.Device.angles
#print axioms CHSH.Gap.Device.symm
#print axioms CHSH.Gap.Device.answer
#print axioms CHSH.Gap.Device.recover
#print axioms CHSH.Gap.Device.realization
#print axioms CHSH.Gap.two_qubits
