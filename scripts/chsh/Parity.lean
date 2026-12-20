import LeanSmallProblems.CHSH.SharedBridge

open CHSH.Quantum CHSH.Quantum.Shared
set_option pp.universes true
set_option format.width 108

#print Rank.Clifford
#print Parity.Out
#print Parity.Law
#print Parity.sign
#print Parity.chi
#print Parity.base
#print Parity.kick
#print Parity.add
#print Parity.born
#print Parity.Physical
#print Parity.IsLaw
#print Parity.target
#print Parity.dist
#print Parity.atom
#print Parity.K
#print Bridge.ghz
#print Bridge.liftT
#print Cube.K
#print Cube.Atoms

#check @Parity.target_law
#check @Parity.physical_law
#check @Parity.extract
#check @Parity.synthesize
#check @Parity.physical_eq
#check @Parity.physical_fits_iff
#check @Parity.sphere_iff
#check @Bridge.binary_iff
#check @Bridge.uniform_iff
#check @Bridge.ghz_iff
#check @Bridge.physical_ghz_iff
#check @Bridge.ghz_law
#check @Bridge.ghz_sphere_iff
#print axioms Parity.target_law
#print axioms Parity.physical_law
#print axioms Parity.extract
#print axioms Parity.synthesize
#print axioms Parity.physical_eq
#print axioms Parity.physical_fits_iff
#print axioms Parity.sphere_iff
#print axioms Bridge.binary_iff
#print axioms Bridge.uniform_iff
#print axioms Bridge.ghz_iff
#print axioms Bridge.physical_ghz_iff
#print axioms Bridge.ghz_law
#print axioms Bridge.ghz_sphere_iff
