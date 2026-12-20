module

public import LeanSmallProblems.CHSH.SharedModel

/-! # Extracting moments, reading a full table and checking a dual certificate -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset InnerProductSpace
namespace CHSH.Quantum.Shared

variable {E H Y B J I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B] [Nonempty Y]

theorem extract [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] Op H} (ha : Rank.Clifford A)
    {w : H} {M : Y → B → Op H} (hw : ⟪w, w⟫ = 1)
    (hs : ∀ y j u z, ⟪u, M y j z⟫ = ⟪M y j u, z⟫)
    (pos : ∀ y j z, 0 ≤ ⟪z, M y j z⟫) (tot : ∀ y z, ∑ j, M y j z = z)
    (cm : ∀ y j x, Function.Commute (A x) (M y j)) :
    ∃ b : Block E Y B, Good b 1 ∧ (∀ y j, b.p y j = ⟪w, M y j w⟫) ∧
      ∀ y j x, ⟪x, b.v y j⟫ = ⟪A x w, M y j w⟫ := by
  let f (y : Y) (j : B) : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪A x w, M y j w⟫
      map_add' := by intros; simp [inner_add_left]
      map_smul' := by intros; simp [real_inner_smul_left] }
  let v := fun y j => (toDual ℝ E).symm (f y j).toContinuousLinearMap
  have eq (y j x) : ⟪x, v y j⟫ = ⟪A x w, M y j w⟫ := by
    rw [real_inner_comm]
    exact toDual_symm_apply (x := x) (y := (f y j).toContinuousLinearMap)
  exact ⟨⟨fun y j => ⟪w, M y j w⟫,v⟩,necessary ha
    ⟨w,M,hw,hs,pos,tot,cm,fun _ _ => rfl,fun y j x => (eq y j x).symm⟩,fun _ _ => rfl,eq⟩

/-- A cell contains Alice's signed direction, the joint setting, and all receiver outcomes. -/
abbrev Cell (E J Y B : Type*) := E × (J → Y) × (J → B)

def joint (k : I → J) (d : I → J → Y → B) : Readout I E Y B (Cell E J Y B) := by
  classical
  exact ⟨fun i c => if ∀ j, j ≠ k i → d i j (c.2.1 j) = c.2.2 j then 1/2 else 0,
    Prod.fst,fun i c => c.2.1 (k i),fun i c => c.2.2 (k i)⟩

/-- Price each active outcome by a containing Lorentz cone. -/
theorem price [Fintype Y] {b : Block E Y B} {t : ℝ} (h : Good b t)
    {a : Y → B → ℝ} {g : Y → B → E} {u : Y → ℝ} {z : Y → E}
    (bound : ∀ y j, a y j + ‖g y j - z y‖ ≤ u y) :
    ∑ y, ∑ j, (a y j * b.p y j + ⟪g y j, b.v y j⟫) ≤
      ((∑ y, u y) + ‖∑ y, z y‖) * t := by
  obtain ⟨_,hv,hp,r,hr⟩ := h
  have row (y : Y) : ∑ j, (a y j * b.p y j + ⟪g y j, b.v y j⟫) ≤
      u y * t + ⟪z y, r⟫ := by
    rw [← hp y, ← hr y, mul_sum, inner_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have q := (le_abs_self _).trans (abs_real_inner_le_norm (g y j - z y) (b.v y j))
    rw [inner_sub_left] at q
    have p := mul_le_mul_of_nonneg_right (bound y j) ((norm_nonneg _).trans (hv y j))
    linarith [mul_le_mul_of_nonneg_left (hv y j) (norm_nonneg (g y j - z y))]
  obtain ⟨y⟩ := ‹Nonempty Y›
  have nr : ‖r‖ ≤ t := by
    rw [← hr y]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hv y j).trans_eq (hp y))
  apply (sum_le_sum (s := univ) fun w _ => row w).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_inner, add_mul]
  exact add_le_add le_rfl (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left nr (norm_nonneg _)))

end CHSH.Quantum.Shared
