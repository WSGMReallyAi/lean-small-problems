import LeanSmallProblems.CHSH.SharedDiagonal
open CHSH.Quantum.Shared
set_option pp.universes true
set_option format.width 106
#print Parity.Physical
#print Parity.target
#print Parity.atom
#print Parity.K
#print Blocks.Encoding
#print Blocks.relative
#print Blocks.flags
#print Blocks.Marginals
#print Blocks.readRows
#print Blocks.Certificate
#print Blocks.FitsRows
#print Diagonal.diag
#print Diagonal.rectangle
#check @Blocks.necessary
#check @Blocks.lift_marginals
#check @Blocks.certificate_iff
#check @Blocks.fits_iff
#check @Blocks.exact_iff
#check @Blocks.relative_iff
#check @Diagonal.signature
#check @Diagonal.finite_match
#check @Diagonal.finite_physical
#check @Diagonal.sharp
#print axioms Blocks.necessary
#print axioms Blocks.lift_marginals
#print axioms Blocks.certificate_iff
#print axioms Blocks.fits_iff
#print axioms Blocks.exact_iff
#print axioms Blocks.relative_iff
#print axioms Diagonal.signature
#print axioms Diagonal.finite_match
#print axioms Diagonal.finite_physical
#print axioms Diagonal.sharp
