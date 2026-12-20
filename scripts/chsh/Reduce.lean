import LeanSmallProblems.CHSH.SharedReduce
import LeanSmallProblems.CHSH.SharedDensity
set_option pp.universes true
set_option format.width 110
open CHSH.Quantum.Shared
#print Reduce.form
#print Reduce.Pattern
#print Reduce.Pattern.realizes
#print Reduce.Pattern.refines
#print Density.edges
#print Density.spread
#check @Reduce.factor
#check @Reduce.norm_form
#check @Reduce.gram_iff
#check @Reduce.transfer
#check @Reduce.inclusion
#check @Reduce.exposed
#check @Reduce.rigid
#check @Density.delete_mass
#check @Density.delete_edges
#check @Density.average
#check @Density.attain
#check @Density.feasible
#check @Density.pair_mean
#check @Density.upper
#print axioms Reduce.factor
#print axioms Reduce.norm_form
#print axioms Reduce.gram_iff
#print axioms Reduce.transfer
#print axioms Reduce.inclusion
#print axioms Reduce.exposed
#print axioms Reduce.rigid
#print axioms Density.delete_mass
#print axioms Density.delete_edges
#print axioms Density.average
#print axioms Density.attain
#print axioms Density.feasible
#print axioms Density.pair_mean
#print axioms Density.upper
