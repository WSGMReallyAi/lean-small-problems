import LeanSmallProblems.CHSH.SpinModulus

open CHSH.Quantum
set_option pp.universes true
set_option format.width 105

#print Spin.Feasible
#print Spin.Strategy.single
#print Global.Compressed
#print Error.Near
#print Error.FourNear
#print Error.Guarantee
#print Width.Within
#print Paper.Region
#print Error.Approximable
#print Error.width
#print Error.distance
#print Error.localError
#print Error.worst
#check @Error.stability
#check @Error.from_four
#check @Error.local_optimum
#check @Error.worst_optimum

#print Bias.PassAt
#print Tilt.gram4
#print Round.Local
#check @Bias.weights
#check @Tilt.mixed_volume
#check @Tilt.det_gap
#check @Bias.four_gap
#check @Error.to_part
#check @Error.cross_gap
#check @Width.greedy
#check @Width.obstruction
#check @Round.near_pair
#check @Round.glue
#check @Round.rounding
#check @Error.distance_bound
#check @Error.distance_modulus

#print axioms Tilt.same_first
#print axioms Tilt.reorder
#print axioms Tilt.blade_norm
#print axioms Tilt.tri_perp
#print axioms Tilt.tri_off
#print axioms Tilt.mixed_volume
#print axioms Tilt.vacuum_plus
#print axioms Tilt.soft_stationary
#print axioms Tilt.norm_trial
#print axioms Tilt.det_gap
#print axioms Bias.soft_limit
#print axioms Bias.trial_unit
#print axioms Bias.trial
#print axioms Bias.collect
#print axioms Bias.first_gap
#print axioms Bias.scale₁
#print axioms Bias.contact
#print axioms Bias.weights
#print axioms Tilt.volume_eq
#print axioms Tilt.swap12
#print axioms Tilt.swap23
#print axioms Tilt.swap34
#print axioms Tilt.turn
#print axioms Tilt.shear
#print axioms Tilt.change_pair
#print axioms Tilt.change_both
#print axioms Bias.first_rotation
#print axioms Bias.det_rotation
#print axioms Bias.geometry
#print axioms Bias.four_gap
#print axioms Round.qpos
#print axioms Round.qsq
#print axioms Round.neg_unit
#print axioms Round.anchored
#print axioms Round.near_corner
#print axioms Round.move
#print axioms Round.corner_control
#print axioms Round.near_pair
#print axioms Round.align
#print axioms Round.orient
#print axioms Round.project
#print axioms Round.glue
#print axioms Round.bend
#print axioms Round.normalize
#print axioms Round.either_side
#print axioms Round.rounding
#print axioms Error.to_part
#print axioms Error.DoubleNear.restrict
#print axioms Error.local_floor
#print axioms Error.cross_gap
#print axioms Width.shift
#print axioms Width.shift_three
#print axioms Width.step
#print axioms Width.triangular
#print axioms Width.greedy
#print axioms Width.four_pack
#print axioms Width.obstruction
#print axioms Error.exact_two
#print axioms Error.metric_glb
#print axioms Error.dist_glb
#print axioms Error.width_one
#print axioms Error.width_glb
#print axioms Error.local_optimum
#print axioms Error.worst_optimum
#print axioms Error.local_le_worst
#print axioms Error.worst_le_dist
#print axioms Error.width_bound
#print axioms Error.fourth_loss
#print axioms Error.distance_bound
#print axioms Error.sharpen
#print axioms Error.distance_modulus
#print axioms Error.modulus
#print axioms Error.stability
#print axioms Error.from_four
