module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound
public import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry

/-! Extract the actual bounded-degree Jacobian estimate (J) from the
assembly in upstream Geometry/RationalReduction.lean.  No additional
mathematical premise is declared. -/

@[expose] public section
namespace OAI.NumberTheory.Vojta.Geometry

theorem erdos677_boundedDegreeJacobianBound :
    ArithmeticJacobian.BoundedDegreeJacobianBound :=
  ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry
    (arithLimitTheorem (Boundary.rational Jacobian.integerJacobianBound))
    (tensorBound InvariantTheory.tensorPrinciple dlogIsometry)

#print axioms Jacobian.integerJacobianBound
#print axioms erdos677_boundedDegreeJacobianBound

end OAI.NumberTheory.Vojta.Geometry
