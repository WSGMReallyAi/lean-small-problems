module
public import LeanSmallProblems.BlackHoles.RotationAxisSpread

/-! # The signed interaction form for variable row energies -/
@[expose] public section
noncomputable section
namespace RotationAxisNetwork
open scoped RealInnerProductSpace

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def edges (G : ι → ι → ℝ) (r z : ι → ℝ) :=
  ∑ i, ∑ j, G i j * r i * r j * (z i - z j) ^ 2

theorem energy (a : ι → V) (r z : ι → ℝ) :
    edges (fun i j => ⟪a i, a j⟫) r z =
      2 * (∑ i, r i * z i ^ 2 * ∑ j, ⟪a i, a j⟫ * r j) -
      2 * ‖∑ i, (r i * z i) • a i‖ ^ 2 := by
  let f : ι → ι → ℝ := fun i j => r i * z i ^ 2 * (⟪a i, a j⟫ * r j)
  have h : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  unfold edges
  calc
    _ = ∑ i, ∑ j, (f i j + f j i -
        2 * (r i * z i * (r j * z j * ⟪a j, a i⟫))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [f]
      rw [real_inner_comm (a i) (a j)]
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h]
      unfold f
      simp only [← Finset.mul_sum]
      ring

theorem nonneg {G : ι → ι → ℝ} {r : ι → ℝ} (z : ι → ℝ)
    (hg : ∀ i j, i ≠ j → 0 ≤ G i j) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ edges G r z := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  by_cases h : i = j
  · simp [h]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hg i j h) (hr i)) (hr j)) (sq_nonneg _)

theorem two (G : Bool → Bool → ℝ) (r z : Bool → ℝ)
    (h : G true false = G false true) :
    edges G r z = 2 * G false true * r false * r true * (z false - z true) ^ 2 := by
  simp only [edges, Fintype.sum_bool, h]
  ring

theorem cut (G : ι → ι → ℝ) (r : ι → ℝ) (b : ι → Bool) :
    edges G r (fun i => if b i then 1 else 0) =
      ∑ i, ∑ j, if b i = b j then 0 else G i j * r i * r j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases hi : b i <;> cases hj : b j <;> norm_num [hi, hj]

theorem all_signs (x : ℝ) : 0 ≤ 1 + x ∧ 0 ≤ 1 - x ↔ |x| ≤ 1 := by
  rw [abs_le]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem overlap {g w : ℝ} (hw : 0 < w) : 0 ≤ 2 * g * w ↔ 0 ≤ g := by
  rw [mul_nonneg_iff_of_pos_right hw]
  constructor <;> intro h <;> linarith

end RotationAxisNetwork
