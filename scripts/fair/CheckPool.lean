import LeanSmallProblems.FairPoolMinimum
import LeanSmallProblems.FairPoolSharp

-- FairPoolCost
#print axioms FairMany.PairBlock.from_view
#print axioms FairMany.PairBlock.view_count
#print axioms FairMany.PairBlock.high_raw
#print axioms FairMany.PairBlock.high_three
#print axioms FairMany.PairBlock.tied_rigid
#print axioms FairMany.PairBlock.locked
#print axioms FairMany.PairBlock.double_rigid
#print axioms FairMany.PairBlock.ordinary_rigid
#print axioms FairMany.PairBlock.rigid_efficient

-- FairPoolEven
#print axioms FairMany.PairBlock.combine_plan
#print axioms FairMany.PairBlock.Supply.route
#print axioms FairMany.PairBlock.Supply.paired
#print axioms FairMany.PairBlock.Supply.even_iff

-- FairPoolExample
#print axioms FairMany.Pool.Example.quota_bound
#print axioms FairMany.Pool.Example.size_C
#print axioms FairMany.Pool.Example.size_left
#print axioms FairMany.Pool.Example.size_right
#print axioms FairMany.Pool.Example.left_in
#print axioms FairMany.Pool.Example.right_out
#print axioms FairMany.Pool.Example.full
#print axioms FairMany.Pool.Example.bonus_mono
#print axioms FairMany.Pool.Example.substitutes
#print axioms FairMany.Pool.Example.strict
#print axioms FairMany.Pool.Example.hit_left
#print axioms FairMany.Pool.Example.hit_right
#print axioms FairMany.Pool.Example.fair

-- FairPoolFill
#print axioms FairMany.Pool.supply_bound
#print axioms FairMany.Pool.realize
#print axioms FairMany.Pool.necessary

-- FairPoolForce
#print axioms FairMany.PairBlock.two_strict
#print axioms FairMany.PairBlock.fair_cap
#print axioms FairMany.PairBlock.force_three

-- FairPoolGap
#print axioms FairMany.PairBlock.Supply.no_spare
#print axioms FairMany.PairBlock.Supply.at_most_one
#print axioms FairMany.PairBlock.Supply.idle
#print axioms FairMany.PairBlock.Supply.total_common
#print axioms FairMany.PairBlock.Supply.exact_cap

-- FairPoolKept
#print axioms FairMany.PairBlock.Supply.needs_both
#print axioms FairMany.PairBlock.rank_size
#print axioms FairMany.PairBlock.Supply.has_gap
#print axioms FairMany.PairBlock.Supply.positive
#print axioms FairMany.PairBlock.common_observers
#print axioms FairMany.PairBlock.Supply.kept_iff

-- FairPoolLarge
#print axioms FairMany.PairBlock.single_high
#print axioms FairMany.PairBlock.one_side
#print axioms FairMany.PairBlock.Supply.large
#print axioms FairMany.PairBlock.Supply.prescribed_iff

-- FairPoolLocal
#print axioms FairMany.Pool.load_sum
#print axioms FairMany.Pool.cut_change
#print axioms FairMany.Pool.decompose

-- FairPoolLock
#print axioms FairMany.PairBlock.triple_pay
#print axioms FairMany.PairBlock.retain_double
#print axioms FairMany.PairBlock.pooled_empty
#print axioms FairMany.PairBlock.retain_regular
#print axioms FairMany.PairBlock.retains_efficient

-- FairPoolMinimum
#print axioms FairMany.PairBlock.Supply.perfect_iff
#print axioms FairMany.PairBlock.Supply.minimum_iff
#print axioms FairMany.PairBlock.Supply.last_window

-- FairPoolOdd
#print axioms FairMany.PairBlock.Supply.odd_plan
#print axioms FairMany.PairBlock.Supply.odd_iff

-- FairPoolOddBound
#print axioms FairMany.PairBlock.small_zero
#print axioms FairMany.PairBlock.Supply.active
#print axioms FairMany.PairBlock.Supply.odd_bound

-- FairPoolPrice
#print axioms FairMany.PairBlock.pay_bill
#print axioms FairMany.PairBlock.price_double
#print axioms FairMany.PairBlock.unit_cost
#print axioms FairMany.PairBlock.price_regular
#print axioms FairMany.PairBlock.base_raw
#print axioms FairMany.PairBlock.price_single
#print axioms FairMany.PairBlock.price_efficient

-- FairPoolRange
#print axioms FairMany.PairBlock.Supply.one
#print axioms FairMany.PairBlock.shares_pair
#print axioms FairMany.PairBlock.Supply.positive_iff
#print axioms FairMany.PairBlock.Supply.goods
#print axioms FairMany.PairBlock.poolCopies_supply

-- FairPoolRank
#print axioms FairMany.PairBlock.view_sub
#print axioms FairMany.PairBlock.view_private
#print axioms FairMany.PairBlock.view_token
#print axioms FairMany.PairBlock.rank_gain
#print axioms FairMany.PairBlock.rank_le
#print axioms FairMany.PairBlock.local_tie
#print axioms FairMany.PairBlock.rank_mono
#print axioms FairMany.PairBlock.pooled_strict
#print axioms FairMany.PairBlock.Supply.substitutes
#print axioms FairMany.PairBlock.Supply.three_tests

-- FairPoolRealize
#print axioms FairMany.PairBlock.Shares.partition
#print axioms FairMany.PairBlock.Shares.split
#print axioms FairMany.PairBlock.unseen
#print axioms FairMany.PairBlock.Comfortable.calm
#print axioms FairMany.PairBlock.Supply.assemble
#print axioms FairMany.PairBlock.Supply.realize

-- FairPoolRoute
#print axioms FairMany.PairBlock.selected
#print axioms FairMany.PairBlock.shape_split

-- FairPoolSeats
#print axioms FairMany.PairBlock.seats
#print axioms FairMany.PairBlock.join_seats

-- FairPoolSharp
#print axioms FairMany.Pool.Example.improves
#print axioms FairMany.Pool.Example.sharp

-- FairPoolSingle
#print axioms FairMany.PairBlock.single_split
#print axioms FairMany.PairBlock.Supply.odd_route

-- FairPoolSplit
#print axioms FairMany.PairBlock.rank_three
#print axioms FairMany.PairBlock.rank_cross
#print axioms FairMany.PairBlock.double_split
#print axioms FairMany.PairBlock.rank_empty
#print axioms FairMany.PairBlock.zero_split

-- FairPoolSteps
#print axioms FairMany.Pool.opposite
#print axioms FairMany.Pool.primitive_bound
#print axioms FairMany.Pool.piece

-- FairPoolTight
#print axioms FairMany.Pool.Example.local_hits
#print axioms FairMany.Pool.Example.bonus_limit
#print axioms FairMany.Pool.Example.passes

-- FairPoolTrade
#print axioms FairMany.PairBlock.Supply.trade
#print axioms FairMany.PairBlock.retag_rank
#print axioms FairMany.PairBlock.retag_pay
#print axioms FairMany.PairBlock.take_size
#print axioms FairMany.PairBlock.pooled_low
#print axioms FairMany.PairBlock.Supply.trade_bound

-- FairPoolWidth
#print axioms FairMany.Pool.usage_le
#print axioms FairMany.Pool.supply_local
#print axioms FairMany.Pool.efficient_iff
#print axioms FairMany.Pool.efficient_iff_width
