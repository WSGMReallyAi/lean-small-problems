import LeanSmallProblems.CHSH.SpinApprox

-- The definitions are unfolded once. The theorem headers retain all universe
-- levels and implicit binders. Use #print in the final section for proof terms.
set_option pp.universes true
set_option format.width 96
#print CHSH.Quantum.Observable
#print CHSH.Quantum.Rank.Clifford
#print CHSH.Quantum.Spin.Strategy
#print CHSH.Quantum.Spin.Strategy.table
#print CHSH.Quantum.Spin.Scalar
set_option pp.funBinderTypes true
#print CHSH.Quantum.Spin.Strategy.single
#print CHSH.Quantum.Spin.Feasible
#print CHSH.Quantum.Spin.Covered
#print CHSH.Quantum.Global.Small
#print CHSH.Quantum.Global.Compressed
set_option pp.funBinderTypes false
#print CHSH.Quantum.Global.Two
#print CHSH.Quantum.Global.Universal
#print CHSH.Quantum.Global.FourTests
#check @CHSH.Quantum.Global.compress_strategy
#check @CHSH.Quantum.Global.resize_single
#check @CHSH.Quantum.Global.obstruction
#check @CHSH.Quantum.Global.classification
#check @CHSH.Quantum.Global.universal_iff
#check @CHSH.Quantum.Global.universal_iff_four
#print CHSH.Quantum.Global.compress_strategy
#print CHSH.Quantum.Global.obstruction
#print CHSH.Quantum.Global.classification
#print CHSH.Quantum.Global.universal_iff_four
#check @CHSH.Quantum.Spin.Strategy.scalar_approx
