import LeanSmallProblems.CHSH.IncidenceAtoms
import LeanSmallProblems.CHSH.IncidenceEnvelope
import LeanSmallProblems.CHSH.IncidenceReadout
import LeanSmallProblems.CHSH.IncidenceBorn

/- Statement audit. Show the model, then all public theorem types and axiom dependencies. -/
set_option format.width 110
set_option pp.universes true
#print CHSH.Incidence.rankOne
#print CHSH.Incidence.coord
#print CHSH.Incidence.energy
#print CHSH.Incidence.block
#print CHSH.Incidence.atom
#print CHSH.Incidence.coef
#print CHSH.Incidence.d
#print CHSH.Incidence.average
#print CHSH.Incidence.envelope
#print CHSH.Incidence.Scale
#print CHSH.Incidence.Scale.scale
#print CHSH.Incidence.plus
#print CHSH.Incidence.axis
#print CHSH.Incidence.weight
#print CHSH.Incidence.Source
#print CHSH.Incidence.Scale.p
#print CHSH.Incidence.Scale.mass
#print CHSH.Incidence.Scale.gram
#print CHSH.Incidence.Scale.source
#print CHSH.Incidence.Scale.effect
set_option pp.universes false

#check @CHSH.Incidence.rankOne_apply
#check @CHSH.Incidence.coord_apply
#check @CHSH.Incidence.energy_apply
#check @CHSH.Incidence.energy_nonneg
#check @CHSH.Incidence.block_apply
#check @CHSH.Incidence.block_nonneg
#check @CHSH.Incidence.atom_nonneg
#check @CHSH.Incidence.atom_identity
#check @CHSH.Incidence.coef_bounds
#check @CHSH.Incidence.split_energy
#check @CHSH.Incidence.filter_seed
#check @CHSH.Incidence.decompose
#check @CHSH.Incidence.frame_apply
#check @CHSH.Incidence.average_apply
#check @CHSH.Incidence.average_nonneg
#check @CHSH.Incidence.envelope_apply
#check @CHSH.Incidence.envelope_nonneg
#check @CHSH.Incidence.star_le
#check @CHSH.Incidence.second_group
#check @CHSH.Incidence.list_le
#check @CHSH.Incidence.young
#check @CHSH.Incidence.coord_le
#check @CHSH.Incidence.Scale.d_pos
#check @CHSH.Incidence.Scale.e_le
#check @CHSH.Incidence.Scale.K_pos
#check @CHSH.Incidence.Scale.one_le
#check @CHSH.Incidence.Scale.scale_le
#check @CHSH.Incidence.Scale.factor
#check @CHSH.Incidence.Scale.tail_factor
#check @CHSH.Incidence.Scale.frame_le
#check @CHSH.Incidence.Scale.block_le
#check @CHSH.Incidence.plus_eq
#check @CHSH.Incidence.plus_nonneg
#check @CHSH.Incidence.plus_of_sum
#check @CHSH.Incidence.sum_axis
#check @CHSH.Incidence.weight_sub
#check @CHSH.Incidence.weight_nonneg
#check @CHSH.Incidence.cross_le
#check @CHSH.Incidence.plus_le_weight
#check @CHSH.Incidence.Source.nonneg
#check @CHSH.Incidence.variance
#check @CHSH.Incidence.block_one
#check @CHSH.Incidence.sum_sq_axis
#check @CHSH.Incidence.energy_axis
#check @CHSH.Incidence.block_axis
#check @CHSH.Incidence.envelope_axis
#check @CHSH.Incidence.envelope_one
#check @CHSH.Incidence.envelope_pos
#check @CHSH.Incidence.Scale.p_pos
#check @CHSH.Incidence.Scale.mass_pos
#check @CHSH.Incidence.Scale.gram_apply
#check @CHSH.Incidence.Scale.gram_axis
#check @CHSH.Incidence.Scale.gram_plus
#check @CHSH.Incidence.Scale.gram_unit
#check @CHSH.Incidence.Scale.effect_apply
#check @CHSH.Incidence.Scale.effect_nonneg
#check @CHSH.Incidence.Scale.effect_plus
#check @CHSH.Incidence.Scale.effect_axis
#check @CHSH.Incidence.Scale.effect_off
#check @CHSH.Incidence.Scale.effect_on

#print axioms CHSH.Incidence.rankOne_apply
#print axioms CHSH.Incidence.coord_apply
#print axioms CHSH.Incidence.energy_apply
#print axioms CHSH.Incidence.energy_nonneg
#print axioms CHSH.Incidence.block_apply
#print axioms CHSH.Incidence.block_nonneg
#print axioms CHSH.Incidence.atom_nonneg
#print axioms CHSH.Incidence.atom_identity
#print axioms CHSH.Incidence.coef_bounds
#print axioms CHSH.Incidence.split_energy
#print axioms CHSH.Incidence.filter_seed
#print axioms CHSH.Incidence.decompose
#print axioms CHSH.Incidence.frame_apply
#print axioms CHSH.Incidence.average_apply
#print axioms CHSH.Incidence.average_nonneg
#print axioms CHSH.Incidence.envelope_apply
#print axioms CHSH.Incidence.envelope_nonneg
#print axioms CHSH.Incidence.star_le
#print axioms CHSH.Incidence.second_group
#print axioms CHSH.Incidence.list_le
#print axioms CHSH.Incidence.young
#print axioms CHSH.Incidence.coord_le
#print axioms CHSH.Incidence.Scale.d_pos
#print axioms CHSH.Incidence.Scale.e_le
#print axioms CHSH.Incidence.Scale.K_pos
#print axioms CHSH.Incidence.Scale.one_le
#print axioms CHSH.Incidence.Scale.scale_le
#print axioms CHSH.Incidence.Scale.factor
#print axioms CHSH.Incidence.Scale.tail_factor
#print axioms CHSH.Incidence.Scale.frame_le
#print axioms CHSH.Incidence.Scale.block_le
#print axioms CHSH.Incidence.plus_eq
#print axioms CHSH.Incidence.plus_nonneg
#print axioms CHSH.Incidence.plus_of_sum
#print axioms CHSH.Incidence.sum_axis
#print axioms CHSH.Incidence.weight_sub
#print axioms CHSH.Incidence.weight_nonneg
#print axioms CHSH.Incidence.cross_le
#print axioms CHSH.Incidence.plus_le_weight
#print axioms CHSH.Incidence.Source.nonneg
#print axioms CHSH.Incidence.variance
#print axioms CHSH.Incidence.block_one
#print axioms CHSH.Incidence.sum_sq_axis
#print axioms CHSH.Incidence.energy_axis
#print axioms CHSH.Incidence.block_axis
#print axioms CHSH.Incidence.envelope_axis
#print axioms CHSH.Incidence.envelope_one
#print axioms CHSH.Incidence.envelope_pos
#print axioms CHSH.Incidence.Scale.p_pos
#print axioms CHSH.Incidence.Scale.mass_pos
#print axioms CHSH.Incidence.Scale.gram_apply
#print axioms CHSH.Incidence.Scale.gram_axis
#print axioms CHSH.Incidence.Scale.gram_plus
#print axioms CHSH.Incidence.Scale.gram_unit
#print axioms CHSH.Incidence.Scale.effect_apply
#print axioms CHSH.Incidence.Scale.effect_nonneg
#print axioms CHSH.Incidence.Scale.effect_plus
#print axioms CHSH.Incidence.Scale.effect_axis
#print axioms CHSH.Incidence.Scale.effect_off
#print axioms CHSH.Incidence.Scale.effect_on
