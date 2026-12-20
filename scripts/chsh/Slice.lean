import LeanSmallProblems.CHSH.SharedEnergy
open CHSH.Quantum.Shared
set_option pp.universes true
set_option format.width 105

#print Parity.Physical
#print Parity.target
#print Parity.atom
#print Slice.Extend
#print Slice.SliceSet
#print Slice.Anchor
#print Slice.Choices
#print Slice.Patterns
#print Slice.Room
#print Freedom.Separate
#print Energy.Probe
#print Energy.cap
#print Energy.Profiles
#print Energy.Approximates
#print Energy.Covers
#print Energy.Budget

#check @Slice.extend_iff
#check @Slice.necessary
#check @Slice.patterns_iff
#check @Slice.one_iff
#check @Slice.room_suffices
#check @Slice.probe_iff
#check @Slice.balls_iff
#check @Energy.split_pair
#check @Energy.fill
#check @Energy.from_profile
#check @Energy.flexible
#check @Energy.project
#check @Energy.sufficient
#check @Energy.probe_budget
#check @Energy.covers_iff
#check @Energy.one_test

#print axioms Slice.extend_iff
#print axioms Slice.necessary
#print axioms Slice.patterns_iff
#print axioms Slice.one_iff
#print axioms Slice.room_suffices
#print axioms Slice.probe_iff
#print axioms Slice.balls_iff
#print axioms Energy.split_pair
#print axioms Energy.fill
#print axioms Energy.from_profile
#print axioms Energy.flexible
#print axioms Energy.project
#print axioms Energy.sufficient
#print axioms Energy.probe_budget
#print axioms Energy.covers_iff
#print axioms Energy.one_test
