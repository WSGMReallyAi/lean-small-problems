import LeanSmallProblems.TopKVoting.FixedPoint.Brouwer
import LeanSmallProblems.TopKVoting.SparseGate
import LeanSmallProblems.TopKVoting.SparsePrices
import LeanSmallProblems.TopKVoting.SparseIntegral
import LeanSmallProblems.TopKVoting.SparseSigned
import LeanSmallProblems.TopKVoting.SparseTerminal
import LeanSmallProblems.TopKVoting.SparseEdges
import LeanSmallProblems.TopKVoting.SparseDegree
import LeanSmallProblems.TopKVoting.SparseEnvelope

#check TopKVoting.SparseGate.prefixSet
#print axioms TopKVoting.SparseGate.prefixSet
#check TopKVoting.SparseGate.mem_prefix
#print axioms TopKVoting.SparseGate.mem_prefix
#check TopKVoting.SparseGate.self_prefix
#print axioms TopKVoting.SparseGate.self_prefix
#check TopKVoting.SparseGate.Gate
#print axioms TopKVoting.SparseGate.Gate
#check TopKVoting.SparseGate.Gate.P
#print axioms TopKVoting.SparseGate.Gate.P
#check TopKVoting.SparseGate.Gate.history
#print axioms TopKVoting.SparseGate.Gate.history
#check TopKVoting.SparseGate.Gate.fits
#print axioms TopKVoting.SparseGate.Gate.fits
#check TopKVoting.SparseGate.Gate.self
#print axioms TopKVoting.SparseGate.Gate.self
#check TopKVoting.SparseGate.Gate.total
#print axioms TopKVoting.SparseGate.Gate.total
#check TopKVoting.SparseGate.Gate.cut
#print axioms TopKVoting.SparseGate.Gate.cut
#check TopKVoting.SparseGate.Gate.tail
#print axioms TopKVoting.SparseGate.Gate.tail
#check TopKVoting.SparsePrices.need
#print axioms TopKVoting.SparsePrices.need
#check TopKVoting.SparsePrices.response
#print axioms TopKVoting.SparsePrices.response
#check TopKVoting.SparsePrices.response_at
#print axioms TopKVoting.SparsePrices.response_at
#check TopKVoting.SparsePrices.continuous_response
#print axioms TopKVoting.SparsePrices.continuous_response
#check TopKVoting.SparsePrices.equilibrium
#print axioms TopKVoting.SparsePrices.equilibrium
#check TopKVoting.SparsePrices.gate_of_equilibrium
#print axioms TopKVoting.SparsePrices.gate_of_equilibrium
#check TopKVoting.SparsePrices.exists_gate
#print axioms TopKVoting.SparsePrices.exists_gate
#check TopKVoting.SparseIntegral.increments
#print axioms TopKVoting.SparseIntegral.increments
#check TopKVoting.SparseIntegral.integrate
#print axioms TopKVoting.SparseIntegral.integrate
#check TopKVoting.SparseIntegral.compare
#print axioms TopKVoting.SparseIntegral.compare
#check TopKVoting.SparseIntegral.simple
#print axioms TopKVoting.SparseIntegral.simple
#check TopKVoting.SparseSigned.Front
#print axioms TopKVoting.SparseSigned.Front
#check TopKVoting.SparseSigned.surplus
#print axioms TopKVoting.SparseSigned.surplus
#check TopKVoting.SparseSigned.shortage
#print axioms TopKVoting.SparseSigned.shortage
#check TopKVoting.SparseSigned.split_sum
#print axioms TopKVoting.SparseSigned.split_sum
#check TopKVoting.SparseSigned.row
#print axioms TopKVoting.SparseSigned.row
#check TopKVoting.SparseSigned.common
#print axioms TopKVoting.SparseSigned.common
#check TopKVoting.SparseTerminal.names
#print axioms TopKVoting.SparseTerminal.names
#check TopKVoting.SparseTerminal.rank
#print axioms TopKVoting.SparseTerminal.rank
#check TopKVoting.SparseTerminal.mass
#print axioms TopKVoting.SparseTerminal.mass
#check TopKVoting.SparseTerminal.mem_names
#print axioms TopKVoting.SparseTerminal.mem_names
#check TopKVoting.SparseTerminal.rank_le
#print axioms TopKVoting.SparseTerminal.rank_le
#check TopKVoting.SparseTerminal.column
#print axioms TopKVoting.SparseTerminal.column
#check TopKVoting.SparseTerminal.front
#print axioms TopKVoting.SparseTerminal.front
#check TopKVoting.SparseTerminal.energy
#print axioms TopKVoting.SparseTerminal.energy
#check TopKVoting.SparseTerminal.Prices
#print axioms TopKVoting.SparseTerminal.Prices
#check TopKVoting.SparseTerminal.prices
#print axioms TopKVoting.SparseTerminal.prices
#check TopKVoting.SparseTerminal.weighted_col
#print axioms TopKVoting.SparseTerminal.weighted_col
#check TopKVoting.SparseTerminal.certificate
#print axioms TopKVoting.SparseTerminal.certificate
#check TopKVoting.SparseTerminal.common
#print axioms TopKVoting.SparseTerminal.common
#check TopKVoting.SparseTerminal.active
#print axioms TopKVoting.SparseTerminal.active
#check TopKVoting.SparseTerminal.universal_of_one
#print axioms TopKVoting.SparseTerminal.universal_of_one
#check TopKVoting.SparseEdges.cost
#print axioms TopKVoting.SparseEdges.cost
#check TopKVoting.SparseEdges.edges
#print axioms TopKVoting.SparseEdges.edges
#check TopKVoting.SparseEdges.orient
#print axioms TopKVoting.SparseEdges.orient
#check TopKVoting.SparseEdges.degree0
#print axioms TopKVoting.SparseEdges.degree0
#check TopKVoting.SparseEdges.outside
#print axioms TopKVoting.SparseEdges.outside
#check TopKVoting.SparseEdges.endpoint
#print axioms TopKVoting.SparseEdges.endpoint
#check TopKVoting.SparseEdges.endpoint_le
#print axioms TopKVoting.SparseEdges.endpoint_le
#check TopKVoting.SparseEdges.degree_endpoint
#print axioms TopKVoting.SparseEdges.degree_endpoint
#check TopKVoting.SparseEdges.edges_endpoint
#print axioms TopKVoting.SparseEdges.edges_endpoint
#check TopKVoting.SparseEdges.endpoint_charge
#print axioms TopKVoting.SparseEdges.endpoint_charge
#check TopKVoting.SparseEdges.budget
#print axioms TopKVoting.SparseEdges.budget
#check TopKVoting.SparseDegree.secondMoment
#print axioms TopKVoting.SparseDegree.secondMoment
#check TopKVoting.SparseDegree.moment
#print axioms TopKVoting.SparseDegree.moment
#check TopKVoting.SparseDegree.squares
#print axioms TopKVoting.SparseDegree.squares
#check TopKVoting.SparseDegree.degree_bound
#print axioms TopKVoting.SparseDegree.degree_bound
#check TopKVoting.SparseDegree.disjoint_weight
#print axioms TopKVoting.SparseDegree.disjoint_weight
#check TopKVoting.SparseDegree.all_weights
#print axioms TopKVoting.SparseDegree.all_weights
#check TopKVoting.SparseEnvelope.gap
#print axioms TopKVoting.SparseEnvelope.gap
#check TopKVoting.SparseEnvelope.charge
#print axioms TopKVoting.SparseEnvelope.charge
#check TopKVoting.SparseEnvelope.envelope
#print axioms TopKVoting.SparseEnvelope.envelope
#check TopKVoting.SparseEnvelope.three
#print axioms TopKVoting.SparseEnvelope.three
#check TopKVoting.SparseEnvelope.low
#print axioms TopKVoting.SparseEnvelope.low
#check TopKVoting.SparseEnvelope.small
#print axioms TopKVoting.SparseEnvelope.small
#check TopKVoting.SparseEnvelope.small_one
#print axioms TopKVoting.SparseEnvelope.small_one
#check TopKVoting.SparseEnvelope.at_three
#print axioms TopKVoting.SparseEnvelope.at_three

#check TopKVoting.FixedPoint.brouwer
#print axioms TopKVoting.FixedPoint.brouwer
