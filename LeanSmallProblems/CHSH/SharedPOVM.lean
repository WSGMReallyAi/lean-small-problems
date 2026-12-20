module

public import LeanSmallProblems.CHSH.SharedFilter

/-! # Realizing the entire normalized block on one Bell representation -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared
open Spin

variable {E H Y B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B]

def Realizes (A : E →ₗ[ℝ] Op H) (b : Block E Y B) : Prop :=
  ∃ (w : H) (M : Y → B → Op H), ⟪w, w⟫ = 1 ∧
    (∀ y j u z, ⟪u, M y j z⟫ = ⟪M y j u, z⟫) ∧
    (∀ y j z, 0 ≤ ⟪z, M y j z⟫) ∧
    (∀ y z, ∑ j, M y j z = z) ∧
    (∀ y j x, Function.Commute (A x) (M y j)) ∧
    (∀ y j, ⟪w, M y j w⟫ = b.p y j) ∧
    (∀ y j x, ⟪A x w, M y j w⟫ = ⟪x, b.v y j⟫)

variable (s : Bell E H) {b : Block E Y B} {r : E}
  (hv : ∀ y j, ‖b.v y j‖ ≤ b.p y j)
  (hp : ∀ y, ∑ j, b.p y j = 1)
  (hr : ∀ y, ∑ j, b.v y j = r)

include hp hr in
lemma total (y : Y) (z : H) : ∑ j, lin s (b.p y j) 1 (b.v y j) z = lin s 1 1 r z := by
  simp only [act, one_smul, sum_add_distrib, ← sum_smul, hp, ← LinearMap.sum_apply, ← map_sum, hr]

include hv hp hr in
lemma interior (lt : ⟪r, r⟫ < 1) : Realizes s.A b := by
  obtain ⟨a,t,h,e⟩ := params lt.le
  obtain ⟨c,d,left,right⟩ := inverse s h e lt
  let S := lin s a t r
  let R := lin s c d r
  let D (y : Y) (j : B) := lin s (b.p y j) 1 (b.v y j)
  let M (y : Y) (j : B) := R.comp ((D y j).comp R)
  refine ⟨S s.w,M,?_,fun y j u z => ?_,fun y j z => ?_,fun y z => ?_,
    fun y j x z => ?_,fun y j => ?_,fun y j x => ?_⟩
  · unfold S
    rw [sym, root s h e, real_inner_comm]
    exact mass_value s 1 r
  · simp only [M, D, R, LinearMap.comp_apply]
    rw [sym s c d, sym s (b.p y j) 1, sym s c d]
  · change 0 ≤ ⟪z, R (D y j (R z))⟫
    unfold R
    rw [sym]
    exact positive s (hv y j) _
  · simp only [M, LinearMap.comp_apply, D, R, ← map_sum, total s hp hr]
    rw [← root s h e, right, left]
  · simp only [M, LinearMap.comp_apply, R, D, commute]
  · simp only [M, LinearMap.comp_apply, R, S, D, left]
    rw [sym s c d, left, mass_value]
  · simp only [M, LinearMap.comp_apply, R, S, D, left]
    rw [sym s c d, commute, left, spin_value]

include hv hp hr in
lemma pure_column (eq : ⟪r, r⟫ = 1) (y : Y) (j : B) : b.v y j = b.p y j • r := by
  have h : ‖r‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at eq
    nlinarith [norm_nonneg r]
  have g (k : B) : 0 ≤ b.p y k - ⟪r, b.v y k⟫ := by
    have le := (le_abs_self _).trans (abs_real_inner_le_norm r (b.v y k))
    rw [h, one_mul] at le
    exact sub_nonneg.mpr (le.trans (hv y k))
  have hg : b.p y j - ⟪r, b.v y j⟫ = 0 := by
    apply le_antisymm _ (g j)
    apply (single_le_sum (f := fun k => b.p y k - ⟪r, b.v y k⟫)
      (fun k _ => g k) (mem_univ j)).trans
    rw [sum_sub_distrib, hp, ← inner_sum, hr, eq, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply le_antisymm _ real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, eq,
    real_inner_comm r, real_inner_self_eq_norm_sq, ← sub_eq_zero.mp hg]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hv y j) 2]

include hv hp hr in
lemma boundary (eq : ⟪r, r⟫ = 1) : Realizes s.A b := by
  obtain ⟨a,t,h,e⟩ := params eq.le
  let w := s.state r a t
  have hw : ⟪w, w⟫ = 1 := s.norm_state r e
  refine ⟨w,fun y j => b.p y j • LinearMap.id,hw,fun y j u z => ?_,fun y j z => ?_,
    fun y z => ?_,fun y j x z => ?_,fun y j => ?_,fun y j x => ?_⟩
  · simp [real_inner_smul_left, real_inner_smul_right]
  · change 0 ≤ ⟪z, b.p y j • z⟫
    rw [real_inner_smul_right]
    exact mul_nonneg ((norm_nonneg _).trans (hv y j)) real_inner_self_nonneg
  · simp [← sum_smul, hp]
  · exact map_smul (s.A x) (b.p y j) z
  · change ⟪w, b.p y j • w⟫ = _
    rw [real_inner_smul_right, hw, mul_one]
  · change ⟪s.A x w, b.p y j • w⟫ = _
    rw [real_inner_smul_right, pure_column hv hp hr eq, real_inner_smul_right,
      s.scalar_value r x h]

theorem realize [Nonempty Y] (valid : Good b 1) : Realizes s.A b := by
  obtain ⟨_,v,p,r,e⟩ := valid
  obtain ⟨y⟩ := ‹Nonempty Y›
  have le : ‖r‖ ≤ 1 := by
    rw [← e y]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun j _ => v y j).trans_eq (p y))
  have hi : ⟪r, r⟫ ≤ 1 := by rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg r]
  rcases hi.eq_or_lt with h|h
  · exact boundary s v p e h
  exact interior s v p e h

end CHSH.Quantum.Shared
