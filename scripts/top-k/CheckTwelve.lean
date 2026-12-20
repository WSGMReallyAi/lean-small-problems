import LeanSmallProblems.TopKVoting.Twelve

-- Statements and dependencies of all results in TopKTwelve.
#check TopKVoting.Twelve.quota_add
#print axioms TopKVoting.Twelve.quota_add
#check TopKVoting.Twelve.Forest.root
#print axioms TopKVoting.Twelve.Forest.root
#check TopKVoting.Twelve.Forest.pred
#print axioms TopKVoting.Twelve.Forest.pred
#check TopKVoting.Twelve.Forest.mid
#print axioms TopKVoting.Twelve.Forest.mid
#check TopKVoting.Twelve.Forest.edge
#print axioms TopKVoting.Twelve.Forest.edge
#check TopKVoting.Twelve.Forest.out
#print axioms TopKVoting.Twelve.Forest.out
#check TopKVoting.Twelve.Forest.max_root
#print axioms TopKVoting.Twelve.Forest.max_root
#check TopKVoting.Twelve.Forest.first_cap
#print axioms TopKVoting.Twelve.Forest.first_cap
#check TopKVoting.Twelve.Forest.middle_bounds
#print axioms TopKVoting.Twelve.Forest.middle_bounds
#check TopKVoting.Twelve.Forest.incoming
#print axioms TopKVoting.Twelve.Forest.incoming
#check TopKVoting.Twelve.Forest.subset_erase
#print axioms TopKVoting.Twelve.Forest.subset_erase
#check TopKVoting.Twelve.Forest.middle_indegree
#print axioms TopKVoting.Twelve.Forest.middle_indegree
#check TopKVoting.Twelve.Forest.root_indegree
#print axioms TopKVoting.Twelve.Forest.root_indegree
#check TopKVoting.Twelve.Forest.middle_mass
#print axioms TopKVoting.Twelve.Forest.middle_mass
#check TopKVoting.Twelve.Forest.middle_count
#print axioms TopKVoting.Twelve.Forest.middle_count
#check TopKVoting.Twelve.Forest.two_roots
#print axioms TopKVoting.Twelve.Forest.two_roots
#check TopKVoting.Twelve.Forest.positive
#print axioms TopKVoting.Twelve.Forest.positive
#check TopKVoting.Twelve.Forest.coverage
#print axioms TopKVoting.Twelve.Forest.coverage
#check TopKVoting.Twelve.Forest.impossible
#print axioms TopKVoting.Twelve.Forest.impossible
#check TopKVoting.Twelve.joint_lower
#print axioms TopKVoting.Twelve.joint_lower
#check TopKVoting.Twelve.joint_total
#print axioms TopKVoting.Twelve.joint_total
#check TopKVoting.Twelve.of_bad
#print axioms TopKVoting.Twelve.of_bad
#check TopKVoting.Polar.upper_three_omissions
#print axioms TopKVoting.Polar.upper_three_omissions
#check TopKVoting.Biased.bounds_three_omissions
#print axioms TopKVoting.Biased.bounds_three_omissions
#check TopKVoting.Biased.separation_three_omissions
#print axioms TopKVoting.Biased.separation_three_omissions
#check TopKVoting.Biased.counterexample12
#print axioms TopKVoting.Biased.counterexample12

-- Baseline checks from the seven-page draft.
#check TopKVoting.Polar.base_nonneg
#print axioms TopKVoting.Polar.base_nonneg
#check TopKVoting.Polar.gain_nonneg
#print axioms TopKVoting.Polar.gain_nonneg
#check TopKVoting.Polar.enough
#print axioms TopKVoting.Polar.enough
#check TopKVoting.Polar.core
#print axioms TopKVoting.Polar.core
#check TopKVoting.Polar.above_of_missing
#print axioms TopKVoting.Polar.above_of_missing
#check TopKVoting.Polar.approval
#print axioms TopKVoting.Polar.approval
#check TopKVoting.Polar.first_above
#print axioms TopKVoting.Polar.first_above
#check TopKVoting.Polar.single
#print axioms TopKVoting.Polar.single
#check TopKVoting.Polar.margins
#print axioms TopKVoting.Polar.margins
#check TopKVoting.Polar.cap
#print axioms TopKVoting.Polar.cap
#check TopKVoting.Polar.upper
#print axioms TopKVoting.Polar.upper
#check TopKVoting.Nonpolar.add_ordered
#print axioms TopKVoting.Nonpolar.add_ordered
#check TopKVoting.Nonpolar.skip_ordered
#print axioms TopKVoting.Nonpolar.skip_ordered
#check TopKVoting.Nonpolar.total
#print axioms TopKVoting.Nonpolar.total
#check TopKVoting.Nonpolar.tail
#print axioms TopKVoting.Nonpolar.tail
#check TopKVoting.Nonpolar.keep
#print axioms TopKVoting.Nonpolar.keep
#check TopKVoting.Nonpolar.omitName
#print axioms TopKVoting.Nonpolar.omitName
#check TopKVoting.Nonpolar.aligned
#print axioms TopKVoting.Nonpolar.aligned
#check TopKVoting.Nonpolar.alignedA
#print axioms TopKVoting.Nonpolar.alignedA
#check TopKVoting.Nonpolar.alignedB
#print axioms TopKVoting.Nonpolar.alignedB
#check TopKVoting.Nonpolar.alignedC
#print axioms TopKVoting.Nonpolar.alignedC
#check TopKVoting.Nonpolar.alignedD
#print axioms TopKVoting.Nonpolar.alignedD
#check TopKVoting.Nonpolar.failure
#print axioms TopKVoting.Nonpolar.failure
#check TopKVoting.Nonpolar.lower
#print axioms TopKVoting.Nonpolar.lower
#check TopKVoting.Nonpolar.separation
#print axioms TopKVoting.Nonpolar.separation
#check TopKVoting.Nonpolar.counterexample
#print axioms TopKVoting.Nonpolar.counterexample
#check TopKVoting.Biased.inversion_binary
#print axioms TopKVoting.Biased.inversion_binary
#check TopKVoting.Biased.suffix_binary
#print axioms TopKVoting.Biased.suffix_binary
#check TopKVoting.Biased.polar_eq
#print axioms TopKVoting.Biased.polar_eq
#check TopKVoting.Biased.transfer
#print axioms TopKVoting.Biased.transfer
#check TopKVoting.Biased.guarantee
#print axioms TopKVoting.Biased.guarantee
#check TopKVoting.Biased.separation
#print axioms TopKVoting.Biased.separation
#check TopKVoting.Biased.counterexample
#print axioms TopKVoting.Biased.counterexample
#check TopKVoting.Nonpolar.certificate
#print axioms TopKVoting.Nonpolar.certificate
#check TopKVoting.Nonpolar.certificate_le
#print axioms TopKVoting.Nonpolar.certificate_le
#check TopKVoting.Nonpolar.quantitative
#print axioms TopKVoting.Nonpolar.quantitative
#check TopKVoting.Nonpolar.afp_bound_fails
#print axioms TopKVoting.Nonpolar.afp_bound_fails
#check TopKVoting.Biased.quantitative
#print axioms TopKVoting.Biased.quantitative
#check TopKVoting.Polar.approval_exact
#print axioms TopKVoting.Polar.approval_exact
#check TopKVoting.Polar.group_size
#print axioms TopKVoting.Polar.group_size
#check TopKVoting.Polar.aggregate
#print axioms TopKVoting.Polar.aggregate
#check TopKVoting.Polar.no_bad
#print axioms TopKVoting.Polar.no_bad
#check TopKVoting.Polar.upper_dense
#print axioms TopKVoting.Polar.upper_dense
#check TopKVoting.Biased.bounds
#print axioms TopKVoting.Biased.bounds
#check TopKVoting.Biased.separation_dense
#print axioms TopKVoting.Biased.separation_dense
#check TopKVoting.Biased.counterexample19
#print axioms TopKVoting.Biased.counterexample19
#check TopKVoting.Paper.consistent_iff
#print axioms TopKVoting.Paper.consistent_iff
#check TopKVoting.Paper.minimax
#print axioms TopKVoting.Paper.minimax
#check TopKVoting.Paper.ratio_le
#print axioms TopKVoting.Paper.ratio_le
#check TopKVoting.Paper.guarantee_iff
#print axioms TopKVoting.Paper.guarantee_iff
