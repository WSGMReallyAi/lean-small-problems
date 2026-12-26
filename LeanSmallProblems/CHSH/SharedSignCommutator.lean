module
public import LeanSmallProblems.CHSH.SharedSignPVM

/-! # Controlling the simultaneous commutators of a family of projections -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
namespace Chord
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [Fintype I] (P : I → Event H) (x : H)

def total := ∑ i, (P i).op x
def energy := ∑ i, ‖(P i).op x‖ ^ 2
def mixed := ∑ i, ∑ j, ‖(P j).op ((P i).op x)‖ ^ 2
def comm (i : I) := total P ((P i).op x) - (P i).op (total P x)
def adjust (a : ℝ) (i : I) := (P i).op x - a • comm P x i

theorem total_inner : ⟪x, total P x⟫ = energy P x := by
  simp only [total, energy, inner_sum, Event.right]

theorem mixed_ge : energy P x ≤ mixed P x := by
  apply sum_le_sum
  intro i _
  have h := single_le_sum (s := univ) (f := fun j => ‖(P j).op ((P i).op x)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rwa [(P i).sq] at h

theorem sum_commutator : ∑ i, comm P x i = 0 := by
  simp only [comm, total, map_sum, sum_sub_distrib]
  rw [sum_comm, sub_self]

theorem sum_adjust (a : ℝ) : ∑ i, adjust P x a i = total P x := by
  rw [show (∑ i, adjust P x a i) = total P x - a • ∑ i, comm P x i by
    simp only [total, adjust, sum_sub_distrib, smul_sum]]
  rw [sum_commutator, smul_zero, sub_zero]

omit [InnerProductSpace ℝ H] [Fintype I] in
theorem sum_bound (s : Finset I) (f : I → H) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2)
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

theorem sub_bound (y : H) : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real]
  linarith [norm_add_sq_real x y, sq_nonneg ‖x + y‖]

theorem comm_bound_aux (i : I) :
    ‖comm P x i‖ ^ 2 ≤ ((Fintype.card I : ℝ) - 1) * 2 *
      ((∑ j, ‖(P j).op ((P i).op x)‖ ^ 2) +
        (∑ j, ‖(P i).op ((P j).op x)‖ ^ 2) - 2 * ‖(P i).op x‖ ^ 2) := by
  classical
  let f := fun j => (P j).op ((P i).op x) - (P i).op ((P j).op x)
  have hf : comm P x i = ∑ j ∈ univ.erase i, f j := by
    simp only [sum_erase_eq_sub (mem_univ i), f, sub_self, sub_zero, sum_sub_distrib,
      comm, total, map_sum]
  rw [hf]
  apply le_trans (sum_bound _ f)
  have hk := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ.erase i) fun j _ =>
      sub_bound ((P j).op ((P i).op x)) ((P i).op ((P j).op x)))
    (Nat.cast_nonneg (α := ℝ) (univ.erase i).card)
  apply le_trans hk
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub hi, Nat.cast_one,
    ← mul_sum, sum_add_distrib, sum_erase_eq_sub (mem_univ i),
    sum_erase_eq_sub (mem_univ i), (P i).sq]
  exact le_of_eq (by ring)

theorem comm_bound :
    ∑ i, ‖comm P x i‖ ^ 2 ≤
      4 * ((Fintype.card I : ℝ) - 1) * (mixed P x - energy P x) := by
  apply le_trans (sum_le_sum (s := univ) fun i _ => comm_bound_aux P x i)
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_comm (f := fun i j => ‖(P i).op ((P j).op x)‖ ^ 2)]
  unfold mixed energy
  exact le_of_eq (by ring)

theorem comm_inner : ∑ i, ⟪(P i).op x, comm P x i⟫ = mixed P x - ‖total P x‖ ^ 2 := by
  simp only [comm, inner_sub_right, sum_sub_distrib, Event.both, ← sum_inner]
  rw [show (∑ i, (P i).op x) = total P x from rfl, real_inner_self_eq_norm_sq]
  simp only [total_inner, energy, mixed]

theorem norm_smul_sq (a : ℝ) : ‖a • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem adjust_eq (a : ℝ) :
    ∑ i, ‖adjust P x a i‖ ^ 2 = energy P x -
       2 * a * (mixed P x - ‖total P x‖ ^ 2) + a ^ 2 * ∑ i, ‖comm P x i‖ ^ 2 := by
  simp only [adjust, norm_sub_sq_real, norm_smul_sq, real_inner_smul_right, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, comm_inner, energy]
  ring

/-- An operator inequality for a family of arbitrary, possibly noncommuting,
orthogonal projections. No finite dimension assumption on their common space. -/
theorem adjust_bound (a : ℝ) (ha : 0 ≤ a)
    (h : 2 * a * ((Fintype.card I : ℝ) - 1) ≤ 1) :
    ∑ i, ‖adjust P x a i‖ ^ 2 ≤
      (1 - 2 * a) * energy P x + 2 * a * ‖total P x‖ ^ 2 := by
  rw [adjust_eq]
  have h₁ := mul_le_mul_of_nonneg_left (comm_bound P x) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left h
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) (sub_nonneg.mpr (mixed_ge P x)))
  linarith only [h₁, h₂]

end Chord

end CHSH.Quantum.Shared.SignQuantum
