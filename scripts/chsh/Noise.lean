import LeanSmallProblems.CHSH.SharedNoise
import LeanSmallProblems.CHSH.SharedProfile
open CHSH.Quantum.Shared
set_option pp.universes true
set_option format.width 108
#print Parity.K
#print Parity.Physical
#print Parity.target
#print Noise.Works
#print Noise.Prices
#print Profile.cost
#print Profile.value
#print Profile.Four
#print Profile.Box

#check @Noise.compact_K
#check @Noise.support_iff
#check @Noise.noisy_iff
#check @Noise.threshold_iff
#check @Noise.budget_iff
#check @Noise.interpolate
#check @Profile.two_optimum
#check @Profile.two_zero
#check @Profile.three_iff

#print axioms Noise.compact_K
#print axioms Noise.support_iff
#print axioms Noise.noisy_iff
#print axioms Noise.threshold_iff
#print axioms Noise.budget_iff
#print axioms Noise.interpolate
#print axioms Profile.two_optimum
#print axioms Profile.two_zero
#print axioms Profile.three_iff
