import LeanSmallProblems.TopKVoting.SparseDual
import LeanSmallProblems.TopKVoting.SparseTransport
import LeanSmallProblems.TopKVoting.SparseContact
import LeanSmallProblems.TopKVoting.SparseMatrix
import LeanSmallProblems.TopKVoting.Channel
import LeanSmallProblems.TopKVoting.VoteChannels

#check TopKVoting.SparseDual.Election
#print axioms TopKVoting.SparseDual.Election
#check TopKVoting.SparseDual.Election.t
#print axioms TopKVoting.SparseDual.Election.t
#check TopKVoting.SparseDual.Election.t0
#print axioms TopKVoting.SparseDual.Election.t0
#check TopKVoting.SparseDual.Election.t1
#print axioms TopKVoting.SparseDual.Election.t1
#check TopKVoting.SparseDual.Election.drop
#print axioms TopKVoting.SparseDual.Election.drop
#check TopKVoting.SparseDual.Election.drop0
#print axioms TopKVoting.SparseDual.Election.drop0
#check TopKVoting.SparseDual.Election.baseline
#print axioms TopKVoting.SparseDual.Election.baseline
#check TopKVoting.SparseDual.Election.baseline_le
#print axioms TopKVoting.SparseDual.Election.baseline_le
#check TopKVoting.SparseDual.Election.total
#print axioms TopKVoting.SparseDual.Election.total
#check TopKVoting.SparseDual.Election.cost
#print axioms TopKVoting.SparseDual.Election.cost
#check TopKVoting.SparseDual.Election.Lower
#print axioms TopKVoting.SparseDual.Election.Lower
#check TopKVoting.SparseDual.Election.normalize
#print axioms TopKVoting.SparseDual.Election.normalize
#check TopKVoting.SparseDual.Election.payoff
#print axioms TopKVoting.SparseDual.Election.payoff
#check TopKVoting.SparseDual.Election.valueAt
#print axioms TopKVoting.SparseDual.Election.valueAt
#check TopKVoting.SparseDual.Election.Valid
#print axioms TopKVoting.SparseDual.Election.Valid
#check TopKVoting.SparseDual.Election.blocker
#print axioms TopKVoting.SparseDual.Election.blocker
#check TopKVoting.SparseDual.Election.alternative
#print axioms TopKVoting.SparseDual.Election.alternative
#check TopKVoting.SparseDual.Election.rate_bounds
#print axioms TopKVoting.SparseDual.Election.rate_bounds
#check TopKVoting.SparseTransport.gain
#print axioms TopKVoting.SparseTransport.gain
#check TopKVoting.SparseTransport.edge_le
#print axioms TopKVoting.SparseTransport.edge_le
#check TopKVoting.SparseTransport.choose_edge
#print axioms TopKVoting.SparseTransport.choose_edge
#check TopKVoting.SparseTransport.Plan
#print axioms TopKVoting.SparseTransport.Plan
#check TopKVoting.SparseTransport.score
#print axioms TopKVoting.SparseTransport.score
#check TopKVoting.SparseTransport.vector
#print axioms TopKVoting.SparseTransport.vector
#check TopKVoting.SparseTransport.score_eq
#print axioms TopKVoting.SparseTransport.score_eq
#check TopKVoting.SparseTransport.score_le
#print axioms TopKVoting.SparseTransport.score_le
#check TopKVoting.SparseTransport.score_max
#print axioms TopKVoting.SparseTransport.score_max
#check TopKVoting.SparseTransport.shift
#print axioms TopKVoting.SparseTransport.shift
#check TopKVoting.SparseTransport.demand
#print axioms TopKVoting.SparseTransport.demand
#check TopKVoting.SparseTransport.dot
#print axioms TopKVoting.SparseTransport.dot
#check TopKVoting.SparseTransport.Ships
#print axioms TopKVoting.SparseTransport.Ships
#check TopKVoting.SparseTransport.support
#print axioms TopKVoting.SparseTransport.support
#check TopKVoting.SparseTransport.every_target
#print axioms TopKVoting.SparseTransport.every_target
#check TopKVoting.SparseTransport.dual
#print axioms TopKVoting.SparseTransport.dual
#check TopKVoting.SparseContact.weighted_zero
#print axioms TopKVoting.SparseContact.weighted_zero
#check TopKVoting.SparseContact.local_zero
#print axioms TopKVoting.SparseContact.local_zero
#check TopKVoting.SparseContact.payment
#print axioms TopKVoting.SparseContact.payment
#check TopKVoting.SparseContact.residue
#print axioms TopKVoting.SparseContact.residue
#check TopKVoting.SparseContact.nonneg
#print axioms TopKVoting.SparseContact.nonneg
#check TopKVoting.SparseContact.gap
#print axioms TopKVoting.SparseContact.gap
#check TopKVoting.SparseContact.equality
#print axioms TopKVoting.SparseContact.equality
#check TopKVoting.SparseMatrix.Table
#print axioms TopKVoting.SparseMatrix.Table
#check TopKVoting.SparseMatrix.group
#print axioms TopKVoting.SparseMatrix.group
#check TopKVoting.SparseMatrix.group_sum
#print axioms TopKVoting.SparseMatrix.group_sum
#check TopKVoting.SparseMatrix.price
#print axioms TopKVoting.SparseMatrix.price
#check TopKVoting.SparseMatrix.group_cost
#print axioms TopKVoting.SparseMatrix.group_cost
#check TopKVoting.SparseMatrix.add_bound
#print axioms TopKVoting.SparseMatrix.add_bound
#check TopKVoting.SparseMatrix.cap
#print axioms TopKVoting.SparseMatrix.cap
#check TopKVoting.SparseMatrix.cap_sum
#print axioms TopKVoting.SparseMatrix.cap_sum
#check TopKVoting.SparseMatrix.domain
#print axioms TopKVoting.SparseMatrix.domain
#check TopKVoting.SparseMatrix.asAttacks
#print axioms TopKVoting.SparseMatrix.asAttacks
#check TopKVoting.SparseMatrix.compress
#print axioms TopKVoting.SparseMatrix.compress
#check TopKVoting.SparseMatrix.compact_iff
#print axioms TopKVoting.SparseMatrix.compact_iff
#check TopKVoting.SparseMatrix.compact
#print axioms TopKVoting.SparseMatrix.compact
#check TopKVoting.SparseMatrix.nonempty
#print axioms TopKVoting.SparseMatrix.nonempty
#check TopKVoting.SparseMatrix.cont
#print axioms TopKVoting.SparseMatrix.cont
#check TopKVoting.SparseMatrix.floor
#print axioms TopKVoting.SparseMatrix.floor
#check TopKVoting.SparseMatrix.saddle
#print axioms TopKVoting.SparseMatrix.saddle
#check TopKVoting.Channel.Edge
#print axioms TopKVoting.Channel.Edge
#check TopKVoting.Channel.use
#print axioms TopKVoting.Channel.use
#check TopKVoting.Channel.column
#print axioms TopKVoting.Channel.column
#check TopKVoting.Channel.linear
#print axioms TopKVoting.Channel.linear
#check TopKVoting.Channel.Sends
#print axioms TopKVoting.Channel.Sends
#check TopKVoting.Channel.weak
#print axioms TopKVoting.Channel.weak
#check TopKVoting.Channel.exact_iff
#print axioms TopKVoting.Channel.exact_iff
#check TopKVoting.Channel.sparse_iff
#print axioms TopKVoting.Channel.sparse_iff
#check TopKVoting.Channel.sparse
#print axioms TopKVoting.Channel.sparse
#check TopKVoting.VoteChannels.allowed
#print axioms TopKVoting.VoteChannels.allowed
#check TopKVoting.VoteChannels.peak
#print axioms TopKVoting.VoteChannels.peak
#check TopKVoting.VoteChannels.peak_le
#print axioms TopKVoting.VoteChannels.peak_le
#check TopKVoting.VoteChannels.peak_at
#print axioms TopKVoting.VoteChannels.peak_at
#check TopKVoting.VoteChannels.peak_shift
#print axioms TopKVoting.VoteChannels.peak_shift
#check TopKVoting.VoteChannels.budget
#print axioms TopKVoting.VoteChannels.budget
#check TopKVoting.VoteChannels.reach
#print axioms TopKVoting.VoteChannels.reach
#check TopKVoting.VoteChannels.expense
#print axioms TopKVoting.VoteChannels.expense
#check TopKVoting.VoteChannels.bill
#print axioms TopKVoting.VoteChannels.bill
#check TopKVoting.VoteChannels.test
#print axioms TopKVoting.VoteChannels.test
#check TopKVoting.VoteChannels.safe_iff
#print axioms TopKVoting.VoteChannels.safe_iff
