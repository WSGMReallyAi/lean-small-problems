module
public import LeanSmallProblems.CHSH.CenteredCoordinates

/-! # The exact common mass in each eigenspace, sliced by the other letters -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Axis
variable {J H : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Probe
variable (B : Probe J H)

omit [DecidableEq J] in
theorem expectQ (j : J) (v : H) : ⟪v, B.Q j v⟫ = ‖B.Q j v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, B.symmQ, B.idemQ]

theorem rest (l : J) (v : H) :
    ∑ j ∈ univ.erase l, ‖B.Q j v‖ ^ 2 = ‖v‖ ^ 2 - ‖B.Q l v‖ ^ 2 := by
  rw [sum_erase_eq_sub (mem_univ _), B.squares]

omit [DecidableEq J] in
theorem off {l j : J} (hj : j ≠ l) (v : H) : B.Q j (B.Q l v) = 0 := by
  classical
  have he := B.rest l (B.Q l v)
  rw [B.idemQ, sub_self] at he
  have hn := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖B.Q k (B.Q l v)‖)).mp he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hn j (mem_erase.mpr ⟨hj, mem_univ _⟩)))

omit [DecidableEq J] in
theorem pythag (v : H) : ‖B.P v‖ ^ 2 + ‖v - B.P v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, B.expect]; ring

omit [DecidableEq J] in
theorem first_mass {v : H} {l : J} {c : ℝ} (h : B.K l v = c • v) (hp : B.P v = v) :
    ‖B.Q l v‖ ^ 2 = c * ‖v‖ ^ 2 := by
  have he := congrArg (fun w => ⟪v, w⟫) h
  simp only [K_apply, hp, inner_add_right, inner_sub_right, ← B.symm, real_inner_smul_right,
    real_inner_self_eq_norm_sq, B.expectQ] at he
  linarith

omit [DecidableEq J] in
theorem second_mass {v : H} {l : J} {c : ℝ} (h : B.K l v = c • v) (hp : B.P v = 0) :
    ‖B.Q l v‖ ^ 2 = (1 - c) * ‖v‖ ^ 2 := by
  have he := congrArg (fun w => ⟪v, w⟫) h
  simp only [K_apply, hp, inner_add_right, inner_sub_right, ← B.symm,
    real_inner_smul_right, map_zero, inner_zero_left, inner_zero_right,
    real_inner_self_eq_norm_sq, B.expectQ] at he
  linarith

theorem all_coords {v : H} {l : J} {c : ℝ} (h : B.K l v = c • v)
    (h0 : 0 < c) (h1 : c < 1) :
    ∑ j ∈ univ.erase l, coords c (B.Q j v) (B.Q j (B.P v)) m = ‖v‖ ^ 2 := by
  have hP : B.K l (B.P v) = c • B.P v := by rw [B.K_commP, h, map_smul]
  have hN : B.K l (v - B.P v) = c • (v - B.P v) := by rw [map_sub, hP, h, smul_sub]
  have hn := B.second_mass hN (by rw [map_sub, B.idem, sub_self])
  have hp := B.first_mass hP (B.idem _)
  have hc : 0 < 1 - c := sub_pos.mpr h1
  simp only [coords, point, ← map_sub, sum_add_distrib, ← sum_div, B.rest, hn, hp]
  rw [← B.pythag v]
  field_simp
  ring

omit [DecidableEq J] in
theorem neutral_type {v : H} (l : J) (h : ¬ (B.read v).Active) :
    B.P v = 0 ∨ B.P v = v ∨ B.Q l v = v ∨ B.Q l v = 0 := by
  by_cases h0 : B.P v = 0
  · exact .inl h0
  by_cases h1 : B.P v = v
  · exact .inr (.inl h1)
  by_cases h2 : B.Q l v = v
  · exact .inr (.inr (.inl h2))
  refine .inr (.inr (.inr ?_))
  by_contra h3
  apply h
  have ha : 0 < ‖v - B.P v‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h1)))
  refine ⟨sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0), ?_, fun j => ?_⟩
  · rw [B.mass]
    change ‖B.P v‖ ^ 2 < _
    linarith only [ha, B.pythag v]
  by_cases hj : l = j
  · subst j
    classical
    have hq : 0 < ‖v - B.Q l v‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h2)))
    rw [norm_sub_sq_real, B.expectQ] at hq
    have hp : 0 < ∑ k ∈ univ.erase l, ‖B.Q k v‖ ^ 2 := by rw [B.rest]; linarith
    obtain ⟨k,hk,hp'⟩ := (sum_pos_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hp
    exact ⟨k, (mem_erase.mp hk).1, hp'⟩
  exact ⟨l, hj, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h3)⟩

variable [CompleteSpace H]

def piece (l : J) (c : ℝ) (j : J) (v : H) : Point :=
  coords c (B.Q j (B.slice l c v)) (B.Q j (B.P (B.slice l c v)))

theorem sum_piece (l : J) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (v : H) :
    ∑ j ∈ univ.erase l, B.piece l c j v m = ‖B.slice l c v‖ ^ 2 :=
  B.all_coords (B.slice_eig l c v) h0 h1

omit [DecidableEq J] in
theorem neutral_piece {l j : J} {c : ℝ} (hj : j ≠ l) (h0 : 0 < c) (h1 : c < 1)
    {v : H} (hn : ¬ (B.read v).Active) : Square (B.piece l c j v) := by
  apply neutral_coords h0 h1
  rcases B.neutral_type l hn with hp | hp | hf | hf
  · left
    rw [← B.slice_P, hp, map_zero, map_zero]
  · right; left
    rw [← B.slice_P, hp]
  · right; right; left
    have he := B.slice_F l c v
    rw [hf] at he
    exact (congrArg (B.Q j) he).trans (B.off hj _)
  right; right; right
  have h := B.slice_eig l c v
  have he := B.slice_F l c v
  rw [hf, map_zero] at he
  rw [K_apply, ← he, map_zero, sub_zero, add_zero] at h
  have hk := congrArg (B.Q j) h
  rw [map_add, map_sub, B.off hj, add_zero, map_smul] at hk
  rw [sub_smul, one_smul, ← hk]
  abel

end Probe

end CHSH.Centered
