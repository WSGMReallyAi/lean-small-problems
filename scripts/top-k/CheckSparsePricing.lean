import LeanSmallProblems.TopKVoting.SparseCone
import LeanSmallProblems.TopKVoting.SparseTruncate
import LeanSmallProblems.TopKVoting.SparseStation
import LeanSmallProblems.TopKVoting.SparseMultiplier
import LeanSmallProblems.TopKVoting.SparseRows
import LeanSmallProblems.TopKVoting.SparseEquilibrium
import LeanSmallProblems.TopKVoting.SparsePricing

#check TopKVoting.SparseCone.Sheet
#print axioms TopKVoting.SparseCone.Sheet
#check TopKVoting.SparseCone.original
#print axioms TopKVoting.SparseCone.original
#check TopKVoting.SparseCone.W
#print axioms TopKVoting.SparseCone.W
#check TopKVoting.SparseCone.b
#print axioms TopKVoting.SparseCone.b
#check TopKVoting.SparseCone.t
#print axioms TopKVoting.SparseCone.t
#check TopKVoting.SparseCone.e
#print axioms TopKVoting.SparseCone.e
#check TopKVoting.SparseCone.excess
#print axioms TopKVoting.SparseCone.excess
#check TopKVoting.SparseCone.cross
#print axioms TopKVoting.SparseCone.cross
#check TopKVoting.SparseCone.E
#print axioms TopKVoting.SparseCone.E
#check TopKVoting.SparseCone.margin
#print axioms TopKVoting.SparseCone.margin
#check TopKVoting.SparseCone.Raw
#print axioms TopKVoting.SparseCone.Raw
#check TopKVoting.SparseCone.Feasible
#print axioms TopKVoting.SparseCone.Feasible
#check TopKVoting.SparseCone.admissible
#print axioms TopKVoting.SparseCone.admissible
#check TopKVoting.SparseCone.initial_E
#print axioms TopKVoting.SparseCone.initial_E
#check TopKVoting.SparseCone.zero
#print axioms TopKVoting.SparseCone.zero
#check TopKVoting.SparseCone.fromSheet
#print axioms TopKVoting.SparseCone.fromSheet
#check TopKVoting.SparseCone.from_energy
#print axioms TopKVoting.SparseCone.from_energy
#check TopKVoting.SparseCone.Raw.add
#print axioms TopKVoting.SparseCone.Raw.add
#check TopKVoting.SparseCone.Raw.smul
#print axioms TopKVoting.SparseCone.Raw.smul
#check TopKVoting.SparseCone.W_add
#print axioms TopKVoting.SparseCone.W_add
#check TopKVoting.SparseCone.W_smul
#print axioms TopKVoting.SparseCone.W_smul
#check TopKVoting.SparseCone.b_add
#print axioms TopKVoting.SparseCone.b_add
#check TopKVoting.SparseCone.b_smul
#print axioms TopKVoting.SparseCone.b_smul
#check TopKVoting.SparseCone.excess_add
#print axioms TopKVoting.SparseCone.excess_add
#check TopKVoting.SparseCone.excess_smul
#print axioms TopKVoting.SparseCone.excess_smul
#check TopKVoting.SparseCone.cross_left
#print axioms TopKVoting.SparseCone.cross_left
#check TopKVoting.SparseCone.cross_right
#print axioms TopKVoting.SparseCone.cross_right
#check TopKVoting.SparseCone.cross_smul_left
#print axioms TopKVoting.SparseCone.cross_smul_left
#check TopKVoting.SparseCone.cross_smul_right
#print axioms TopKVoting.SparseCone.cross_smul_right
#check TopKVoting.SparseCone.E_add
#print axioms TopKVoting.SparseCone.E_add
#check TopKVoting.SparseCone.E_smul
#print axioms TopKVoting.SparseCone.E_smul
#check TopKVoting.SparseCone.Feasible.add
#print axioms TopKVoting.SparseCone.Feasible.add
#check TopKVoting.SparseCone.Feasible.smul
#print axioms TopKVoting.SparseCone.Feasible.smul
#check TopKVoting.SparseCone.Feasible.w_le
#print axioms TopKVoting.SparseCone.Feasible.w_le
#check TopKVoting.SparseCone.Feasible.sq_le
#print axioms TopKVoting.SparseCone.Feasible.sq_le
#check TopKVoting.SparseTruncate.w0
#print axioms TopKVoting.SparseTruncate.w0
#check TopKVoting.SparseTruncate.p0
#print axioms TopKVoting.SparseTruncate.p0
#check TopKVoting.SparseTruncate.x0
#print axioms TopKVoting.SparseTruncate.x0
#check TopKVoting.SparseTruncate.I0
#print axioms TopKVoting.SparseTruncate.I0
#check TopKVoting.SparseTruncate.W0
#print axioms TopKVoting.SparseTruncate.W0
#check TopKVoting.SparseTruncate.b0
#print axioms TopKVoting.SparseTruncate.b0
#check TopKVoting.SparseTruncate.E0
#print axioms TopKVoting.SparseTruncate.E0
#check TopKVoting.SparseTruncate.t_le
#print axioms TopKVoting.SparseTruncate.t_le
#check TopKVoting.SparseTruncate.bound
#print axioms TopKVoting.SparseTruncate.bound
#check TopKVoting.SparseTruncate.nonneg
#print axioms TopKVoting.SparseTruncate.nonneg
#check TopKVoting.SparseTruncate.weights
#print axioms TopKVoting.SparseTruncate.weights
#check TopKVoting.SparseTruncate.sizes
#print axioms TopKVoting.SparseTruncate.sizes
#check TopKVoting.SparseTruncate.clip_sum
#print axioms TopKVoting.SparseTruncate.clip_sum
#check TopKVoting.SparseTruncate.clip_sub
#print axioms TopKVoting.SparseTruncate.clip_sub
#check TopKVoting.SparseTruncate.clip
#print axioms TopKVoting.SparseTruncate.clip
#check TopKVoting.SparseTruncate.feasible_clip
#print axioms TopKVoting.SparseTruncate.feasible_clip
#check TopKVoting.SparseTruncate.clip_margin
#print axioms TopKVoting.SparseTruncate.clip_margin
#check TopKVoting.SparseTruncate.ceiling
#print axioms TopKVoting.SparseTruncate.ceiling
#check TopKVoting.SparseTruncate.reduce
#print axioms TopKVoting.SparseTruncate.reduce
#check TopKVoting.SparseStation.closedAll
#print axioms TopKVoting.SparseStation.closedAll
#check TopKVoting.SparseStation.closed_raw
#print axioms TopKVoting.SparseStation.closed_raw
#check TopKVoting.SparseStation.closed
#print axioms TopKVoting.SparseStation.closed
#check TopKVoting.SparseStation.continuous_margin
#print axioms TopKVoting.SparseStation.continuous_margin
#check TopKVoting.SparseStation.Minimum
#print axioms TopKVoting.SparseStation.Minimum
#check TopKVoting.SparseStation.minimum
#print axioms TopKVoting.SparseStation.minimum
#check TopKVoting.SparseStation.linearAt
#print axioms TopKVoting.SparseStation.linearAt
#check TopKVoting.SparseStation.Stationary
#print axioms TopKVoting.SparseStation.Stationary
#check TopKVoting.SparseStation.expansion
#print axioms TopKVoting.SparseStation.expansion
#check TopKVoting.SparseStation.right_sign
#print axioms TopKVoting.SparseStation.right_sign
#check TopKVoting.SparseStation.derivative
#print axioms TopKVoting.SparseStation.derivative
#check TopKVoting.SparseStation.stationary
#print axioms TopKVoting.SparseStation.stationary
#check TopKVoting.SparseStation.balance
#print axioms TopKVoting.SparseStation.balance
#check TopKVoting.SparseStation.margin_eq
#print axioms TopKVoting.SparseStation.margin_eq
#check TopKVoting.SparseStation.extremum
#print axioms TopKVoting.SparseStation.extremum
#check TopKVoting.SparseStation.uniform_iff
#print axioms TopKVoting.SparseStation.uniform_iff
#check TopKVoting.SparseStation.target_iff
#print axioms TopKVoting.SparseStation.target_iff
#check TopKVoting.SparseMultiplier.separate
#print axioms TopKVoting.SparseMultiplier.separate
#check TopKVoting.SparseMultiplier.Price
#print axioms TopKVoting.SparseMultiplier.Price
#check TopKVoting.SparseMultiplier.score
#print axioms TopKVoting.SparseMultiplier.score
#check TopKVoting.SparseMultiplier.score_add
#print axioms TopKVoting.SparseMultiplier.score_add
#check TopKVoting.SparseMultiplier.score_smul
#print axioms TopKVoting.SparseMultiplier.score_smul
#check TopKVoting.SparseMultiplier.normal
#print axioms TopKVoting.SparseMultiplier.normal
#check TopKVoting.SparseMultiplier.slater
#print axioms TopKVoting.SparseMultiplier.slater
#check TopKVoting.SparseMultiplier.price_iff
#print axioms TopKVoting.SparseMultiplier.price_iff
#check TopKVoting.SparseMultiplier.contact
#print axioms TopKVoting.SparseMultiplier.contact
#check TopKVoting.SparseRows.Allowed
#print axioms TopKVoting.SparseRows.Allowed
#check TopKVoting.SparseRows.listed
#print axioms TopKVoting.SparseRows.listed
#check TopKVoting.SparseRows.slack
#print axioms TopKVoting.SparseRows.slack
#check TopKVoting.SparseRows.row
#print axioms TopKVoting.SparseRows.row
#check TopKVoting.SparseRows.actual
#print axioms TopKVoting.SparseRows.actual
#check TopKVoting.SparseRows.Tests
#print axioms TopKVoting.SparseRows.Tests
#check TopKVoting.SparseRows.voters
#print axioms TopKVoting.SparseRows.voters
#check TopKVoting.SparseRows.worlds
#print axioms TopKVoting.SparseRows.worlds
#check TopKVoting.SparseRows.split_score
#print axioms TopKVoting.SparseRows.split_score
#check TopKVoting.SparseRows.allowed
#print axioms TopKVoting.SparseRows.allowed
#check TopKVoting.SparseRows.Tests.price
#print axioms TopKVoting.SparseRows.Tests.price
#check TopKVoting.SparseRows.weight_test
#print axioms TopKVoting.SparseRows.weight_test
#check TopKVoting.SparseRows.world_test
#print axioms TopKVoting.SparseRows.world_test
#check TopKVoting.SparseRows.tests_iff
#print axioms TopKVoting.SparseRows.tests_iff
#check TopKVoting.SparseEquilibrium.Certificate
#print axioms TopKVoting.SparseEquilibrium.Certificate
#check TopKVoting.SparseEquilibrium.Certificate.stationary
#print axioms TopKVoting.SparseEquilibrium.Certificate.stationary
#check TopKVoting.SparseEquilibrium.certify
#print axioms TopKVoting.SparseEquilibrium.certify
#check TopKVoting.SparseEquilibrium.certified_iff
#print axioms TopKVoting.SparseEquilibrium.certified_iff
#check TopKVoting.SparseEquilibrium.Certificate.positive
#print axioms TopKVoting.SparseEquilibrium.Certificate.positive
#check TopKVoting.SparseEquilibrium.Certificate.total
#print axioms TopKVoting.SparseEquilibrium.Certificate.total
#check TopKVoting.SparseEquilibrium.limits
#print axioms TopKVoting.SparseEquilibrium.limits
#check TopKVoting.SparseEquilibrium.target
#print axioms TopKVoting.SparseEquilibrium.target
#check TopKVoting.SparsePricing.heads
#print axioms TopKVoting.SparsePricing.heads
#check TopKVoting.SparsePricing.nonzero
#print axioms TopKVoting.SparsePricing.nonzero
#check TopKVoting.SparsePricing.Bound
#print axioms TopKVoting.SparsePricing.Bound
#check TopKVoting.SparsePricing.criterion
#print axioms TopKVoting.SparsePricing.criterion
#check TopKVoting.SparsePricing.certified
#print axioms TopKVoting.SparsePricing.certified
