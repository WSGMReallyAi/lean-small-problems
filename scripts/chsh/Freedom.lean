import LeanSmallProblems.CHSH.SharedIncidence
import LeanSmallProblems.CHSH.SharedBox
import LeanSmallProblems.CHSH.SharedPolygon
open CHSH.Quantum.Shared
set_option pp.universes true
set_option format.width 106

#print Parity.Physical
#print Parity.target
#print Parity.atom
#print Freedom.Partial
#print Freedom.Agrees
#print Freedom.At
#print Freedom.dial
#print Freedom.Box
#print Freedom.mask
#print Freedom.Isolate
#print Freedom.row
#print Freedom.spanRows
#print Ranges.family
#print Ranges.Robust
#print Noise.Prices
#print Polygon.Sides

#check @Freedom.partial_iff
#check @Freedom.face_atom
#check @Freedom.forced
#check @Freedom.simultaneous
#check @Freedom.erase_rows
#check @Freedom.box_iff
#check @Freedom.isolate_iff
#check @Freedom.incidence_iff
#check @Ranges.robust_iff
#check @Ranges.robust_budget_iff
#check @Ranges.line_iff
#check @Polygon.whole
#check @Polygon.intersects
#check @Polygon.distance_iff

#print axioms Freedom.partial_iff
#print axioms Freedom.face_atom
#print axioms Freedom.forced
#print axioms Freedom.simultaneous
#print axioms Freedom.erase_rows
#print axioms Freedom.box_iff
#print axioms Freedom.isolate_iff
#print axioms Freedom.incidence_iff
#print axioms Ranges.robust_iff
#print axioms Ranges.robust_budget_iff
#print axioms Ranges.line_iff
#print axioms Polygon.whole
#print axioms Polygon.intersects
#print axioms Polygon.distance_iff
