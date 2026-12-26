import LeanSmallProblems.TopKVoting.SparseBlock
import LeanSmallProblems.TopKVoting.SparseBalance
import LeanSmallProblems.TopKVoting.SparseSlope
import LeanSmallProblems.TopKVoting.SparseStages
import LeanSmallProblems.TopKVoting.SparsePerturb
import LeanSmallProblems.TopKVoting.SparseTangent

#check TopKVoting.SparseBlock.Block
#print axioms TopKVoting.SparseBlock.Block
#check TopKVoting.SparseBlock.Block.W
#print axioms TopKVoting.SparseBlock.Block.W
#check TopKVoting.SparseBlock.Block.b
#print axioms TopKVoting.SparseBlock.Block.b
#check TopKVoting.SparseBlock.Block.T
#print axioms TopKVoting.SparseBlock.Block.T
#check TopKVoting.SparseBlock.Block.E
#print axioms TopKVoting.SparseBlock.Block.E
#check TopKVoting.SparseBlock.Block.W0
#print axioms TopKVoting.SparseBlock.Block.W0
#check TopKVoting.SparseBlock.Block.b0
#print axioms TopKVoting.SparseBlock.Block.b0
#check TopKVoting.SparseBlock.Block.T0
#print axioms TopKVoting.SparseBlock.Block.T0
#check TopKVoting.SparseBlock.Block.first
#print axioms TopKVoting.SparseBlock.Block.first
#check TopKVoting.SparseBlock.Block.row
#print axioms TopKVoting.SparseBlock.Block.row
#check TopKVoting.SparseBlock.Block.E0
#print axioms TopKVoting.SparseBlock.Block.E0
#check TopKVoting.SparseBlock.Block.T1
#print axioms TopKVoting.SparseBlock.Block.T1
#check TopKVoting.SparseBlock.Block.join
#print axioms TopKVoting.SparseBlock.Block.join
#check TopKVoting.SparseBlock.Block.join_W
#print axioms TopKVoting.SparseBlock.Block.join_W
#check TopKVoting.SparseBlock.Block.join_b
#print axioms TopKVoting.SparseBlock.Block.join_b
#check TopKVoting.SparseBlock.Block.join_T
#print axioms TopKVoting.SparseBlock.Block.join_T
#check TopKVoting.SparseBlock.Block.join_E
#print axioms TopKVoting.SparseBlock.Block.join_E
#check TopKVoting.SparseBlock.Block.scale
#print axioms TopKVoting.SparseBlock.Block.scale
#check TopKVoting.SparseBlock.Block.scale_W
#print axioms TopKVoting.SparseBlock.Block.scale_W
#check TopKVoting.SparseBlock.Block.scale_b
#print axioms TopKVoting.SparseBlock.Block.scale_b
#check TopKVoting.SparseBlock.Block.scale_T
#print axioms TopKVoting.SparseBlock.Block.scale_T
#check TopKVoting.SparseBlock.Block.scale_E
#print axioms TopKVoting.SparseBlock.Block.scale_E
#check TopKVoting.SparseBalance.pack
#print axioms TopKVoting.SparseBalance.pack
#check TopKVoting.SparseBalance.packed
#print axioms TopKVoting.SparseBalance.packed
#check TopKVoting.SparseBalance.height
#print axioms TopKVoting.SparseBalance.height
#check TopKVoting.SparseBalance.height_bound
#print axioms TopKVoting.SparseBalance.height_bound
#check TopKVoting.SparseBalance.seen
#print axioms TopKVoting.SparseBalance.seen
#check TopKVoting.SparseBalance.unpack
#print axioms TopKVoting.SparseBalance.unpack
#check TopKVoting.SparseBalance.unpacked
#print axioms TopKVoting.SparseBalance.unpacked
#check TopKVoting.SparseBalance.Balanced
#print axioms TopKVoting.SparseBalance.Balanced
#check TopKVoting.SparseBalance.Linear
#print axioms TopKVoting.SparseBalance.Linear
#check TopKVoting.SparseBalance.uniform_iff
#print axioms TopKVoting.SparseBalance.uniform_iff
#check TopKVoting.SparseBalance.linear_iff
#print axioms TopKVoting.SparseBalance.linear_iff
#check TopKVoting.SparseBalance.balanced_target
#print axioms TopKVoting.SparseBalance.balanced_target
#check TopKVoting.SparseSlope.empty
#print axioms TopKVoting.SparseSlope.empty
#check TopKVoting.SparseSlope.single
#print axioms TopKVoting.SparseSlope.single
#check TopKVoting.SparseSlope.delta
#print axioms TopKVoting.SparseSlope.delta
#check TopKVoting.SparseSlope.cost
#print axioms TopKVoting.SparseSlope.cost
#check TopKVoting.SparseSlope.price
#print axioms TopKVoting.SparseSlope.price
#check TopKVoting.SparseSlope.empty_zero
#print axioms TopKVoting.SparseSlope.empty_zero
#check TopKVoting.SparseSlope.single_eq
#print axioms TopKVoting.SparseSlope.single_eq
#check TopKVoting.SparseSlope.join
#print axioms TopKVoting.SparseSlope.join
#check TopKVoting.SparseSlope.copies
#print axioms TopKVoting.SparseSlope.copies
#check TopKVoting.SparseSlope.rational_test
#print axioms TopKVoting.SparseSlope.rational_test
#check TopKVoting.SparseSlope.balanced_zero
#print axioms TopKVoting.SparseSlope.balanced_zero
#check TopKVoting.SparseSlope.cross
#print axioms TopKVoting.SparseSlope.cross
#check TopKVoting.SparseSlope.lows
#print axioms TopKVoting.SparseSlope.lows
#check TopKVoting.SparseSlope.has_zero
#print axioms TopKVoting.SparseSlope.has_zero
#check TopKVoting.SparseSlope.ceiling
#print axioms TopKVoting.SparseSlope.ceiling
#check TopKVoting.SparseSlope.supporting
#print axioms TopKVoting.SparseSlope.supporting
#check TopKVoting.SparseSlope.price_iff
#print axioms TopKVoting.SparseSlope.price_iff
#check TopKVoting.SparseSlope.uniform_iff
#print axioms TopKVoting.SparseSlope.uniform_iff
#check TopKVoting.SparseSlope.target
#print axioms TopKVoting.SparseSlope.target
#check TopKVoting.SparseStages.Schedule
#print axioms TopKVoting.SparseStages.Schedule
#check TopKVoting.SparseStages.Schedule.W
#print axioms TopKVoting.SparseStages.Schedule.W
#check TopKVoting.SparseStages.Schedule.b
#print axioms TopKVoting.SparseStages.Schedule.b
#check TopKVoting.SparseStages.Schedule.t
#print axioms TopKVoting.SparseStages.Schedule.t
#check TopKVoting.SparseStages.Schedule.R
#print axioms TopKVoting.SparseStages.Schedule.R
#check TopKVoting.SparseStages.Schedule.rem
#print axioms TopKVoting.SparseStages.Schedule.rem
#check TopKVoting.SparseStages.Schedule.rem0
#print axioms TopKVoting.SparseStages.Schedule.rem0
#check TopKVoting.SparseStages.Schedule.key
#print axioms TopKVoting.SparseStages.Schedule.key
#check TopKVoting.SparseStages.Schedule.seen
#print axioms TopKVoting.SparseStages.Schedule.seen
#check TopKVoting.SparseStages.Schedule.X
#print axioms TopKVoting.SparseStages.Schedule.X
#check TopKVoting.SparseStages.Schedule.I
#print axioms TopKVoting.SparseStages.Schedule.I
#check TopKVoting.SparseStages.Schedule.box
#print axioms TopKVoting.SparseStages.Schedule.box
#check TopKVoting.SparseStages.Schedule.bounds
#print axioms TopKVoting.SparseStages.Schedule.bounds
#check TopKVoting.SparseStages.Schedule.front
#print axioms TopKVoting.SparseStages.Schedule.front
#check TopKVoting.SparseStages.Schedule.order
#print axioms TopKVoting.SparseStages.Schedule.order
#check TopKVoting.SparseStages.Schedule.block
#print axioms TopKVoting.SparseStages.Schedule.block
#check TopKVoting.SparseStages.Schedule.mass
#print axioms TopKVoting.SparseStages.Schedule.mass
#check TopKVoting.SparseStages.Schedule.energy
#print axioms TopKVoting.SparseStages.Schedule.energy
#check TopKVoting.SparseStages.Schedule.restrict
#print axioms TopKVoting.SparseStages.Schedule.restrict
#check TopKVoting.SparsePerturb.w
#print axioms TopKVoting.SparsePerturb.w
#check TopKVoting.SparsePerturb.p
#print axioms TopKVoting.SparsePerturb.p
#check TopKVoting.SparsePerturb.t
#print axioms TopKVoting.SparsePerturb.t
#check TopKVoting.SparsePerturb.reward
#print axioms TopKVoting.SparsePerturb.reward
#check TopKVoting.SparsePerturb.weights
#print axioms TopKVoting.SparsePerturb.weights
#check TopKVoting.SparsePerturb.widths
#print axioms TopKVoting.SparsePerturb.widths
#check TopKVoting.SparsePerturb.fit
#print axioms TopKVoting.SparsePerturb.fit
#check TopKVoting.SparsePerturb.earn
#print axioms TopKVoting.SparsePerturb.earn
#check TopKVoting.SparsePerturb.trim
#print axioms TopKVoting.SparsePerturb.trim
#check TopKVoting.SparsePerturb.trim_bound
#print axioms TopKVoting.SparsePerturb.trim_bound
#check TopKVoting.SparsePerturb.Extra
#print axioms TopKVoting.SparsePerturb.Extra
#check TopKVoting.SparsePerturb.grow
#print axioms TopKVoting.SparsePerturb.grow
#check TopKVoting.SparsePerturb.grow_bound
#print axioms TopKVoting.SparsePerturb.grow_bound
#check TopKVoting.SparseTangent.z
#print axioms TopKVoting.SparseTangent.z
#check TopKVoting.SparseTangent.strip
#print axioms TopKVoting.SparseTangent.strip
#check TopKVoting.SparseTangent.removed
#print axioms TopKVoting.SparseTangent.removed
#check TopKVoting.SparseTangent.available
#print axioms TopKVoting.SparseTangent.available
#check TopKVoting.SparseTangent.cnt
#print axioms TopKVoting.SparseTangent.cnt
#check TopKVoting.SparseTangent.strip_count
#print axioms TopKVoting.SparseTangent.strip_count
#check TopKVoting.SparseTangent.strip_mass
#print axioms TopKVoting.SparseTangent.strip_mass
#check TopKVoting.SparseTangent.strip_coverage
#print axioms TopKVoting.SparseTangent.strip_coverage
#check TopKVoting.SparseTangent.first
#print axioms TopKVoting.SparseTangent.first
#check TopKVoting.SparseTangent.endStage
#print axioms TopKVoting.SparseTangent.endStage
#check TopKVoting.SparseTangent.first_mass
#print axioms TopKVoting.SparseTangent.first_mass
#check TopKVoting.SparseTangent.end_mass
#print axioms TopKVoting.SparseTangent.end_mass
#check TopKVoting.SparseTangent.extra
#print axioms TopKVoting.SparseTangent.extra
#check TopKVoting.SparseTangent.strip_test
#print axioms TopKVoting.SparseTangent.strip_test
#check TopKVoting.SparseTangent.first_test
#print axioms TopKVoting.SparseTangent.first_test
#check TopKVoting.SparseTangent.squeeze
#print axioms TopKVoting.SparseTangent.squeeze
#check TopKVoting.SparseTangent.unique
#print axioms TopKVoting.SparseTangent.unique
#check TopKVoting.SparseTangent.target_iff
#print axioms TopKVoting.SparseTangent.target_iff
