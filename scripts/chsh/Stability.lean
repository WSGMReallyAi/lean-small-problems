import LeanSmallProblems.CHSH.SpinTwoRows

open CHSH.Quantum
set_option pp.universes true
set_option format.width 105

#print Error.cut
#print Error.Near
#print Error.Guarantee
#print Cap.Fits
#print Cap.Tests
#check @Limit.fullBell
#check @Error.uniform_iff
#check @Error.weighted_uniform_iff
#check @Error.finite_iff
#check @Error.optimum
#check @Error.universal_optimum
#check @Error.zero_iff
#check @Error.two_rows
#check @Error.transfer
#check @Error.nearby_exact
#check @Error.cap_witness
#check @Error.cap_stability
#check @Error.tilt_gap
#check @Error.width_gap

#print axioms Spin.Bell.realize
#print axioms Limit.fullBell
#print axioms Error.cut_le
#print axioms Error.restore
#print axioms Error.near_iff
#print axioms Error.weighted_iff
#print axioms Error.move_entry
#print axioms Error.transfer
#print axioms Error.nearby_exact
#print axioms Error.Near.restrict
#print axioms Error.finite_center
#print axioms Error.realize_center
#print axioms Error.uniform_iff
#print axioms Error.finite_iff
#print axioms Error.weighted_uniform_iff
#print axioms Error.Near.mono
#print axioms Error.closed
#print axioms Error.near_one
#print axioms Error.minimum
#print axioms Error.optimum
#print axioms Error.universal_optimum
#print axioms Error.zero_iff
#print axioms Error.cap_witness
#print axioms Error.cap_stability
#print axioms Error.tilt_gap
#print axioms Error.width_gap
#print axioms Error.select_pair
#print axioms Error.two_rows
