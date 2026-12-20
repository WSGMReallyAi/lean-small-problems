import LeanSmallProblems.CHSH.SpinSharp

set_option pp.universes true
set_option format.width 96
open CHSH.Quantum
#print Paper.Model
#print Paper.OnlyOne
#print Paper.Realizes
#print Paper.Region
#print Paper.Universal
#print Paper.Doubled
#print Paper.Four
#check @Paper.single_iff
#check @Paper.realizes_iff
#check @Paper.region_iff
#check @Paper.sufficient
#check @Paper.obstruction
#check @Paper.classification
#check @Spin.perfect_table
#check @Spin.scalar_lower
#check @Spin.scalar_threshold

#print axioms Paper.single_iff
#print axioms Paper.inner_unit
#print axioms Paper.realizes_iff
#print axioms Paper.feasible_iff
#print axioms Paper.compressed_iff
#print axioms Paper.region_iff
#print axioms Paper.raiseSpace
#print axioms Paper.relabel
#print axioms Paper.sufficient
#print axioms Paper.obstruction
#print axioms Paper.universal_iff
#print axioms Paper.four_iff
#print axioms Paper.doubled_iff
#print axioms Paper.classification
#print axioms Spin.Strategy.scalar_center
#print axioms Spin.perfect_table
#print axioms Spin.scalar_lower
#print axioms Spin.unit_center
#print axioms Spin.scalar_threshold
