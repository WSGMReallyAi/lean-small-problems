import LeanSmallProblems.TopKVoting.LogBudget
import LeanSmallProblems.TopKVoting.RandomUpper
import LeanSmallProblems.TopKVoting.SparseReplication
import LeanSmallProblems.TopKVoting.SparseCopyRate
import LeanSmallProblems.TopKVoting.SparseFailure
import LeanSmallProblems.TopKVoting.SparseRetention
import LeanSmallProblems.TopKVoting.SparseExtract
import LeanSmallProblems.TopKVoting.SparseReturn
import LeanSmallProblems.TopKVoting.SparseCoefficient

#check TopKVoting.LogBudget.tangent
#print axioms TopKVoting.LogBudget.tangent
#check TopKVoting.LogBudget.reserve
#print axioms TopKVoting.LogBudget.reserve
#check TopKVoting.LogBudget.rate
#print axioms TopKVoting.LogBudget.rate
#check TopKVoting.LogBudget.before
#print axioms TopKVoting.LogBudget.before
#check TopKVoting.LogBudget.step
#print axioms TopKVoting.LogBudget.step
#check TopKVoting.LogBudget.grows
#print axioms TopKVoting.LogBudget.grows
#check TopKVoting.LogBudget.prior
#print axioms TopKVoting.LogBudget.prior
#check TopKVoting.LogBudget.telescope
#print axioms TopKVoting.LogBudget.telescope
#check TopKVoting.LogBudget.weight
#print axioms TopKVoting.LogBudget.weight
#check TopKVoting.LogBudget.price
#print axioms TopKVoting.LogBudget.price
#check TopKVoting.LogBudget.weight_nonneg
#print axioms TopKVoting.LogBudget.weight_nonneg
#check TopKVoting.LogBudget.price_nonneg
#print axioms TopKVoting.LogBudget.price_nonneg
#check TopKVoting.LogBudget.ledger
#print axioms TopKVoting.LogBudget.ledger
#check TopKVoting.LogBudget.row
#print axioms TopKVoting.LogBudget.row
#check TopKVoting.RandomUpper.start
#print axioms TopKVoting.RandomUpper.start
#check TopKVoting.RandomUpper.combine
#print axioms TopKVoting.RandomUpper.combine
#check TopKVoting.RandomUpper.origin
#print axioms TopKVoting.RandomUpper.origin
#check TopKVoting.RandomUpper.mass
#print axioms TopKVoting.RandomUpper.mass
#check TopKVoting.RandomUpper.mass_sum
#print axioms TopKVoting.RandomUpper.mass_sum
#check TopKVoting.RandomUpper.prefix_le
#print axioms TopKVoting.RandomUpper.prefix_le
#check TopKVoting.RandomUpper.normalized
#print axioms TopKVoting.RandomUpper.normalized
#check TopKVoting.RandomUpper.upper
#print axioms TopKVoting.RandomUpper.upper
#check TopKVoting.SparseReplication.key
#print axioms TopKVoting.SparseReplication.key
#check TopKVoting.SparseReplication.radius
#print axioms TopKVoting.SparseReplication.radius
#check TopKVoting.SparseReplication.localCost
#print axioms TopKVoting.SparseReplication.localCost
#check TopKVoting.SparseReplication.row
#print axioms TopKVoting.SparseReplication.row
#check TopKVoting.SparseReplication.hit
#print axioms TopKVoting.SparseReplication.hit
#check TopKVoting.SparseReplication.drop
#print axioms TopKVoting.SparseReplication.drop
#check TopKVoting.SparseReplication.each
#print axioms TopKVoting.SparseReplication.each
#check TopKVoting.SparseReplication.all_cost
#print axioms TopKVoting.SparseReplication.all_cost
#check TopKVoting.SparseReplication.col
#print axioms TopKVoting.SparseReplication.col
#check TopKVoting.SparseReplication.price_row
#print axioms TopKVoting.SparseReplication.price_row
#check TopKVoting.SparseReplication.total
#print axioms TopKVoting.SparseReplication.total
#check TopKVoting.SparseReplication.subset
#print axioms TopKVoting.SparseReplication.subset
#check TopKVoting.SparseReplication.realize
#print axioms TopKVoting.SparseReplication.realize
#check TopKVoting.SparseReplication.envelope
#print axioms TopKVoting.SparseReplication.envelope
#check TopKVoting.SparseCopyRate.gap
#print axioms TopKVoting.SparseCopyRate.gap
#check TopKVoting.SparseCopyRate.arithmetic
#print axioms TopKVoting.SparseCopyRate.arithmetic
#check TopKVoting.SparseCopyRate.bound
#print axioms TopKVoting.SparseCopyRate.bound
#check TopKVoting.SparseCopyRate.eventually
#print axioms TopKVoting.SparseCopyRate.eventually
#check TopKVoting.SparseFailure.Model
#print axioms TopKVoting.SparseFailure.Model
#check TopKVoting.SparseFailure.from_failure
#print axioms TopKVoting.SparseFailure.from_failure
#check TopKVoting.SparseFailure.Model.X
#print axioms TopKVoting.SparseFailure.Model.X
#check TopKVoting.SparseFailure.Model.Z
#print axioms TopKVoting.SparseFailure.Model.Z
#check TopKVoting.SparseFailure.Model.B
#print axioms TopKVoting.SparseFailure.Model.B
#check TopKVoting.SparseFailure.Model.M
#print axioms TopKVoting.SparseFailure.Model.M
#check TopKVoting.SparseFailure.Model.g
#print axioms TopKVoting.SparseFailure.Model.g
#check TopKVoting.SparseFailure.Model.p
#print axioms TopKVoting.SparseFailure.Model.p
#check TopKVoting.SparseFailure.Model.start
#print axioms TopKVoting.SparseFailure.Model.start
#check TopKVoting.SparseFailure.Model.pre
#print axioms TopKVoting.SparseFailure.Model.pre
#check TopKVoting.SparseFailure.Model.stop
#print axioms TopKVoting.SparseFailure.Model.stop
#check TopKVoting.SparseFailure.Model.keep
#print axioms TopKVoting.SparseFailure.Model.keep
#check TopKVoting.SparseFailure.Model.x1
#print axioms TopKVoting.SparseFailure.Model.x1
#check TopKVoting.SparseFailure.Model.xd
#print axioms TopKVoting.SparseFailure.Model.xd
#check TopKVoting.SparseFailure.Model.wins
#print axioms TopKVoting.SparseFailure.Model.wins
#check TopKVoting.SparseFailure.Model.p1
#print axioms TopKVoting.SparseFailure.Model.p1
#check TopKVoting.SparseFailure.Model.p0
#print axioms TopKVoting.SparseFailure.Model.p0
#check TopKVoting.SparseFailure.Model.zx
#print axioms TopKVoting.SparseFailure.Model.zx
#check TopKVoting.SparseFailure.Model.gap
#print axioms TopKVoting.SparseFailure.Model.gap
#check TopKVoting.SparseFailure.Model.prior_bound
#print axioms TopKVoting.SparseFailure.Model.prior_bound
#check TopKVoting.SparseFailure.Model.b1
#print axioms TopKVoting.SparseFailure.Model.b1
#check TopKVoting.SparseFailure.Model.m1
#print axioms TopKVoting.SparseFailure.Model.m1
#check TopKVoting.SparseFailure.Model.mpos
#print axioms TopKVoting.SparseFailure.Model.mpos
#check TopKVoting.SparseFailure.Model.g0
#print axioms TopKVoting.SparseFailure.Model.g0
#check TopKVoting.SparseFailure.Model.g1
#print axioms TopKVoting.SparseFailure.Model.g1
#check TopKVoting.SparseFailure.Model.reserve
#print axioms TopKVoting.SparseFailure.Model.reserve
#check TopKVoting.SparseFailure.Model.start0
#print axioms TopKVoting.SparseFailure.Model.start0
#check TopKVoting.SparseFailure.Model.start1
#print axioms TopKVoting.SparseFailure.Model.start1
#check TopKVoting.SparseFailure.Model.pre0
#print axioms TopKVoting.SparseFailure.Model.pre0
#check TopKVoting.SparseFailure.Model.rises
#print axioms TopKVoting.SparseFailure.Model.rises
#check TopKVoting.SparseFailure.Model.stop0
#print axioms TopKVoting.SparseFailure.Model.stop0
#check TopKVoting.SparseFailure.Model.stop1
#print axioms TopKVoting.SparseFailure.Model.stop1
#check TopKVoting.SparseFailure.Model.keep0
#print axioms TopKVoting.SparseFailure.Model.keep0
#check TopKVoting.SparseFailure.Model.keep1
#print axioms TopKVoting.SparseFailure.Model.keep1
#check TopKVoting.SparseFailure.Model.paid
#print axioms TopKVoting.SparseFailure.Model.paid
#check TopKVoting.SparseFailure.Model.omitted
#print axioms TopKVoting.SparseFailure.Model.omitted
#check TopKVoting.SparseFailure.Model.retained
#print axioms TopKVoting.SparseFailure.Model.retained
#check TopKVoting.SparseRetention.loss
#print axioms TopKVoting.SparseRetention.loss
#check TopKVoting.SparseRetention.tangent_bound
#print axioms TopKVoting.SparseRetention.tangent_bound
#check TopKVoting.SparseRetention.initial
#print axioms TopKVoting.SparseRetention.initial
#check TopKVoting.SparseRetention.spent
#print axioms TopKVoting.SparseRetention.spent
#check TopKVoting.SparseRetention.kept
#print axioms TopKVoting.SparseRetention.kept
#check TopKVoting.SparseExtract.key
#print axioms TopKVoting.SparseExtract.key
#check TopKVoting.SparseExtract.wt
#print axioms TopKVoting.SparseExtract.wt
#check TopKVoting.SparseExtract.part
#print axioms TopKVoting.SparseExtract.part
#check TopKVoting.SparseExtract.bill
#print axioms TopKVoting.SparseExtract.bill
#check TopKVoting.SparseExtract.reserve
#print axioms TopKVoting.SparseExtract.reserve
#check TopKVoting.SparseExtract.X
#print axioms TopKVoting.SparseExtract.X
#check TopKVoting.SparseExtract.cost
#print axioms TopKVoting.SparseExtract.cost
#check TopKVoting.SparseExtract.seen
#print axioms TopKVoting.SparseExtract.seen
#check TopKVoting.SparseExtract.cover
#print axioms TopKVoting.SparseExtract.cover
#check TopKVoting.SparseExtract.part0
#print axioms TopKVoting.SparseExtract.part0
#check TopKVoting.SparseExtract.bill0
#print axioms TopKVoting.SparseExtract.bill0
#check TopKVoting.SparseExtract.reserve0
#print axioms TopKVoting.SparseExtract.reserve0
#check TopKVoting.SparseExtract.cost0
#print axioms TopKVoting.SparseExtract.cost0
#check TopKVoting.SparseExtract.sum_part
#print axioms TopKVoting.SparseExtract.sum_part
#check TopKVoting.SparseExtract.sum_bill
#print axioms TopKVoting.SparseExtract.sum_bill
#check TopKVoting.SparseExtract.self
#print axioms TopKVoting.SparseExtract.self
#check TopKVoting.SparseExtract.order
#print axioms TopKVoting.SparseExtract.order
#check TopKVoting.SparseExtract.reference
#print axioms TopKVoting.SparseExtract.reference
#check TopKVoting.SparseExtract.columns
#print axioms TopKVoting.SparseExtract.columns
#check TopKVoting.SparseExtract.block
#print axioms TopKVoting.SparseExtract.block
#check TopKVoting.SparseExtract.total
#print axioms TopKVoting.SparseExtract.total
#check TopKVoting.SparseExtract.height
#print axioms TopKVoting.SparseExtract.height
#check TopKVoting.SparseExtract.size
#print axioms TopKVoting.SparseExtract.size
#check TopKVoting.SparseExtract.per_ballot
#print axioms TopKVoting.SparseExtract.per_ballot
#check TopKVoting.SparseExtract.energy
#print axioms TopKVoting.SparseExtract.energy
#check TopKVoting.SparseReturn.pricing
#print axioms TopKVoting.SparseReturn.pricing
#check TopKVoting.SparseReturn.support
#print axioms TopKVoting.SparseReturn.support
#check TopKVoting.SparseReturn.consequence
#print axioms TopKVoting.SparseReturn.consequence
#check TopKVoting.SparseReturn.finite
#print axioms TopKVoting.SparseReturn.finite
#check TopKVoting.SparseReturn.vanishing
#print axioms TopKVoting.SparseReturn.vanishing
#check TopKVoting.SparseReturn.eventual
#print axioms TopKVoting.SparseReturn.eventual
#check TopKVoting.SparseCoefficient.ratios
#print axioms TopKVoting.SparseCoefficient.ratios
#check TopKVoting.SparseCoefficient.C
#print axioms TopKVoting.SparseCoefficient.C
#check TopKVoting.SparseCoefficient.exampleElection
#print axioms TopKVoting.SparseCoefficient.exampleElection
#check TopKVoting.SparseCoefficient.contains
#print axioms TopKVoting.SparseCoefficient.contains
#check TopKVoting.SparseCoefficient.nonnegative
#print axioms TopKVoting.SparseCoefficient.nonnegative
#check TopKVoting.SparseCoefficient.zero_le
#print axioms TopKVoting.SparseCoefficient.zero_le
#check TopKVoting.SparseCoefficient.bounded
#print axioms TopKVoting.SparseCoefficient.bounded
#check TopKVoting.SparseCoefficient.uniform
#print axioms TopKVoting.SparseCoefficient.uniform
#check TopKVoting.SparseCoefficient.below
#print axioms TopKVoting.SparseCoefficient.below
#check TopKVoting.SparseCoefficient.above
#print axioms TopKVoting.SparseCoefficient.above
#check TopKVoting.SparseCoefficient.tendsto
#print axioms TopKVoting.SparseCoefficient.tendsto
#check TopKVoting.SparseCoefficient.band
#print axioms TopKVoting.SparseCoefficient.band
#check TopKVoting.SparseCoefficient.equality
#print axioms TopKVoting.SparseCoefficient.equality
#check TopKVoting.SparseCoefficient.exact_cuts
#print axioms TopKVoting.SparseCoefficient.exact_cuts
