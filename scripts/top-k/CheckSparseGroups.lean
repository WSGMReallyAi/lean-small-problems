import LeanSmallProblems.TopKVoting.SparseOrders
import LeanSmallProblems.TopKVoting.SparseBatch
import LeanSmallProblems.TopKVoting.SparseRegroup
import LeanSmallProblems.TopKVoting.SparseOffers
import LeanSmallProblems.TopKVoting.SparseCoalitions
import LeanSmallProblems.TopKVoting.SparseScalar
import LeanSmallProblems.TopKVoting.SparseFine

#check TopKVoting.SparseOrders.dominate
#print axioms TopKVoting.SparseOrders.dominate
#check TopKVoting.SparseOrders.Funded
#print axioms TopKVoting.SparseOrders.Funded
#check TopKVoting.SparseOrders.weak
#print axioms TopKVoting.SparseOrders.weak
#check TopKVoting.SparseOrders.exact_iff
#print axioms TopKVoting.SparseOrders.exact_iff
#check TopKVoting.SparseBatch.Action
#print axioms TopKVoting.SparseBatch.Action
#check TopKVoting.SparseBatch.Plan
#print axioms TopKVoting.SparseBatch.Plan
#check TopKVoting.SparseBatch.net
#print axioms TopKVoting.SparseBatch.net
#check TopKVoting.SparseBatch.charge
#print axioms TopKVoting.SparseBatch.charge
#check TopKVoting.SparseBatch.total
#print axioms TopKVoting.SparseBatch.total
#check TopKVoting.SparseBatch.bill
#print axioms TopKVoting.SparseBatch.bill
#check TopKVoting.SparseBatch.Flow
#print axioms TopKVoting.SparseBatch.Flow
#check TopKVoting.SparseBatch.vector
#print axioms TopKVoting.SparseBatch.vector
#check TopKVoting.SparseBatch.demand
#print axioms TopKVoting.SparseBatch.demand
#check TopKVoting.SparseBatch.funded_iff
#print axioms TopKVoting.SparseBatch.funded_iff
#check TopKVoting.SparseBatch.score
#print axioms TopKVoting.SparseBatch.score
#check TopKVoting.SparseBatch.Valid
#print axioms TopKVoting.SparseBatch.Valid
#check TopKVoting.SparseBatch.pair
#print axioms TopKVoting.SparseBatch.pair
#check TopKVoting.SparseBatch.target
#print axioms TopKVoting.SparseBatch.target
#check TopKVoting.SparseBatch.flow_iff
#print axioms TopKVoting.SparseBatch.flow_iff
#check TopKVoting.SparseBatch.idle
#print axioms TopKVoting.SparseBatch.idle
#check TopKVoting.SparseBatch.direct
#print axioms TopKVoting.SparseBatch.direct
#check TopKVoting.SparseBatch.relay
#print axioms TopKVoting.SparseBatch.relay
#check TopKVoting.SparseBatch.score_le
#print axioms TopKVoting.SparseBatch.score_le
#check TopKVoting.SparseRegroup.smaller
#print axioms TopKVoting.SparseRegroup.smaller
#check TopKVoting.SparseRegroup.Uniform
#print axioms TopKVoting.SparseRegroup.Uniform
#check TopKVoting.SparseRegroup.refine_groups
#print axioms TopKVoting.SparseRegroup.refine_groups
#check TopKVoting.SparseRegroup.unused
#print axioms TopKVoting.SparseRegroup.unused
#check TopKVoting.SparseRegroup.quota
#print axioms TopKVoting.SparseRegroup.quota
#check TopKVoting.SparseRegroup.Flexible
#print axioms TopKVoting.SparseRegroup.Flexible
#check TopKVoting.SparseRegroup.agrees
#print axioms TopKVoting.SparseRegroup.agrees
#check TopKVoting.SparseRegroup.flexible_iff
#print axioms TopKVoting.SparseRegroup.flexible_iff
#check TopKVoting.SparseRegroup.Checked
#print axioms TopKVoting.SparseRegroup.Checked
#check TopKVoting.SparseRegroup.checked_iff
#print axioms TopKVoting.SparseRegroup.checked_iff
#check TopKVoting.SparseRegroup.target
#print axioms TopKVoting.SparseRegroup.target
#check TopKVoting.SparseOffers.Offer
#print axioms TopKVoting.SparseOffers.Offer
#check TopKVoting.SparseOffers.Mix
#print axioms TopKVoting.SparseOffers.Mix
#check TopKVoting.SparseOffers.dot
#print axioms TopKVoting.SparseOffers.dot
#check TopKVoting.SparseOffers.add
#print axioms TopKVoting.SparseOffers.add
#check TopKVoting.SparseOffers.mul
#print axioms TopKVoting.SparseOffers.mul
#check TopKVoting.SparseOffers.Priced
#print axioms TopKVoting.SparseOffers.Priced
#check TopKVoting.SparseOffers.Priced.any
#print axioms TopKVoting.SparseOffers.Priced.any
#check TopKVoting.SparseOffers.Lower
#print axioms TopKVoting.SparseOffers.Lower
#check TopKVoting.SparseOffers.Priced.lower
#print axioms TopKVoting.SparseOffers.Priced.lower
#check TopKVoting.SparseOffers.vector
#print axioms TopKVoting.SparseOffers.vector
#check TopKVoting.SparseOffers.vector_add
#print axioms TopKVoting.SparseOffers.vector_add
#check TopKVoting.SparseOffers.vector_smul
#print axioms TopKVoting.SparseOffers.vector_smul
#check TopKVoting.SparseOffers.space
#print axioms TopKVoting.SparseOffers.space
#check TopKVoting.SparseOffers.convex
#print axioms TopKVoting.SparseOffers.convex
#check TopKVoting.SparseOffers.no_gain
#print axioms TopKVoting.SparseOffers.no_gain
#check TopKVoting.SparseOffers.exact_iff
#print axioms TopKVoting.SparseOffers.exact_iff
#check TopKVoting.SparseCoalitions.component
#print axioms TopKVoting.SparseCoalitions.component
#check TopKVoting.SparseCoalitions.offers
#print axioms TopKVoting.SparseCoalitions.offers
#check TopKVoting.SparseCoalitions.capacity
#print axioms TopKVoting.SparseCoalitions.capacity
#check TopKVoting.SparseCoalitions.Common
#print axioms TopKVoting.SparseCoalitions.Common
#check TopKVoting.SparseCoalitions.identity
#print axioms TopKVoting.SparseCoalitions.identity
#check TopKVoting.SparseCoalitions.prices
#print axioms TopKVoting.SparseCoalitions.prices
#check TopKVoting.SparseCoalitions.flat
#print axioms TopKVoting.SparseCoalitions.flat
#check TopKVoting.SparseCoalitions.reachable
#print axioms TopKVoting.SparseCoalitions.reachable
#check TopKVoting.SparseCoalitions.dual
#print axioms TopKVoting.SparseCoalitions.dual
#check TopKVoting.SparseCoalitions.refine_groups
#print axioms TopKVoting.SparseCoalitions.refine_groups
#check TopKVoting.SparseScalar.preceding
#print axioms TopKVoting.SparseScalar.preceding
#check TopKVoting.SparseScalar.totalCost
#print axioms TopKVoting.SparseScalar.totalCost
#check TopKVoting.SparseScalar.scalar
#print axioms TopKVoting.SparseScalar.scalar
#check TopKVoting.SparseScalar.Aggregate
#print axioms TopKVoting.SparseScalar.Aggregate
#check TopKVoting.SparseScalar.atom
#print axioms TopKVoting.SparseScalar.atom
#check TopKVoting.SparseScalar.Aggregate.plus
#print axioms TopKVoting.SparseScalar.Aggregate.plus
#check TopKVoting.SparseScalar.Aggregate.scale
#print axioms TopKVoting.SparseScalar.Aggregate.scale
#check TopKVoting.SparseScalar.aggregate
#print axioms TopKVoting.SparseScalar.aggregate
#check TopKVoting.SparseScalar.extend
#print axioms TopKVoting.SparseScalar.extend
#check TopKVoting.SparseScalar.lift
#print axioms TopKVoting.SparseScalar.lift
#check TopKVoting.SparseScalar.one_group
#print axioms TopKVoting.SparseScalar.one_group
#check TopKVoting.SparseScalar.one_plan
#print axioms TopKVoting.SparseScalar.one_plan
#check TopKVoting.SparseFine.fine
#print axioms TopKVoting.SparseFine.fine
#check TopKVoting.SparseFine.bundled
#print axioms TopKVoting.SparseFine.bundled
#check TopKVoting.SparseFine.Complete
#print axioms TopKVoting.SparseFine.Complete
#check TopKVoting.SparseFine.bundled_add
#print axioms TopKVoting.SparseFine.bundled_add
#check TopKVoting.SparseFine.bundled_scale
#print axioms TopKVoting.SparseFine.bundled_scale
#check TopKVoting.SparseFine.atom
#print axioms TopKVoting.SparseFine.atom
#check TopKVoting.SparseFine.combine
#print axioms TopKVoting.SparseFine.combine
#check TopKVoting.SparseFine.restrict
#print axioms TopKVoting.SparseFine.restrict
#check TopKVoting.SparseFine.decompose
#print axioms TopKVoting.SparseFine.decompose
#check TopKVoting.SparseFine.fine_iff
#print axioms TopKVoting.SparseFine.fine_iff
#check TopKVoting.SparseFine.exact_iff
#print axioms TopKVoting.SparseFine.exact_iff
#check TopKVoting.SparseFine.universal
#print axioms TopKVoting.SparseFine.universal
#check TopKVoting.SparseFine.target
#print axioms TopKVoting.SparseFine.target
