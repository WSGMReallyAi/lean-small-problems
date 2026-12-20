module
public import LeanSmallProblems.BlackHoles.RotationGramMass

/-! # Two common profiles for the second-order Maxwell and metric equations -/
@[expose] public section
noncomputable section
namespace RotationFieldSplit
open RotationGramMass

variable {I A : Type*} [Fintype I] [Fintype A]

def weight (q : I → ℝ) := ∑ i, q i ^ 2

def beta (a : I → A → ℝ) (q : I → ℝ) (i : I) :=
  ∑ j, a i j * channel a (fun k => q k ^ 2) j

theorem total (a : I → A → ℝ) (q : I → ℝ) :
    ∑ i, q i ^ 2 * beta a q i = ∑ j, (channel a (fun k => q k ^ 2) j) ^ 2 := by
  simp only [beta, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq]
  conv_rhs =>
    lhs
    unfold channel
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

variable {q c : I → ℝ} {u : ℝ}

theorem centered (h : ∑ i, q i ^ 2 * c i = weight q * u) :
    ∑ i, q i * (q i * (c i - u)) = 0 := by
  simp_rw [← mul_assoc, ← sq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h]
  simp [weight]

variable {X Y G H : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

def fields (q c : I → ℝ) (u : ℝ) (U V : X) (i : I) :=
  (q i * u) • U + (q i * (c i - u)) • V

theorem parallel (h : ∑ i, q i ^ 2 * c i = weight q * u) (U V : X) :
    ∑ i, q i • fields q c u U V i = (weight q * u) • U := by
  simp only [fields, smul_add, smul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul, centered h, zero_smul, add_zero]
  simp only [← mul_assoc, ← sq, ← Finset.sum_mul, weight]

/-- The two Maxwell equations have the same forcing. The metric correction
couples only to U. The subscripts i may include vanishing charges. -/
theorem combine (L : X →ₗ[ℝ] Y) (R : G →ₗ[ℝ] Y) (T : X →ₗ[ℝ] H) (D : G →ₗ[ℝ] H)
    (h : ∑ i, q i ^ 2 * c i = weight q * u)
    {U V : X} {g : G} {f : Y} {z : H}
    (hp : L U + R g = f) (ht : L V = f)
    (hg : D g + weight q • T U = weight q • z) :
    (∀ i, L (fields q c u U V i) + q i • R (u • g) = (q i * c i) • f) ∧
    D (u • g) + T (∑ i, q i • fields q c u U V i) = (∑ i, q i ^ 2 * c i) • z := by
  constructor
  · intro i
    simp only [fields, map_add, map_smul, ht, smul_smul]
    simp only [← hp, mul_sub, sub_smul, smul_add]
    abel
  · rw [parallel h, h, map_smul, map_smul, mul_comm (weight q), mul_smul, mul_smul,
      ← smul_add, hg]

end RotationFieldSplit
