module

public import LeanSmallProblems.CHSH.SharedPOVM

/-! # Exact reduction of mixtures of active quantum blocks to cone feasibility -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared
open Spin

universe u
variable {I : Type u} {E H Y B C : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype B] [Nonempty Y]

omit [Fintype B] [Nonempty Y] in
lemma effect_bound {A : E →ₗ[ℝ] Op H} (ha : Rank.Clifford A) {w : H}
    {M : Op H} (pos : ∀ z, 0 ≤ ⟪z, M z⟫) (comm : ∀ x, Function.Commute (A x) M)
    {v : E} (matchv : ∀ x, ⟪A x w, M w⟫ = ⟪x, v⟫) : ‖v‖ ≤ ⟪w, M w⟫ := by
  by_cases hz : v = 0
  · simpa [hz] using pos w
  have e := pos (‖v‖ • w - A v w)
  have sq : A v (A v w) = ⟪v, v⟫ • w := by
    have h := ha.anti v v w
    rw [mul_smul, ← two_smul ℝ] at h
    exact smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) h
  rw [map_sub, map_smul, ← comm v w, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    ← ha.sym v w, ← ha.sym v (A v w), sq, real_inner_smul_left, matchv,
    real_inner_self_eq_norm_sq] at e
  apply le_of_mul_le_mul_left _ (show 0 < ‖v‖ ^ 2 by positivity)
  linarith

theorem necessary {A : E →ₗ[ℝ] Op H} (ha : Rank.Clifford A) {b : Block E Y B}
    (h : Realizes A b) : Good b 1 := by
  obtain ⟨w,M,hw,_,pos,total,comm,hp,hv⟩ := h
  refine ⟨zero_le_one, fun y j => ?_, fun y => ?_, ?_⟩
  · rw [← hp]
    exact effect_bound ha (pos y j) (comm y j) (hv y j)
  · simp only [← hp, ← inner_sum, total, hw]
  · obtain ⟨y⟩ := ‹Nonempty Y›
    refine ⟨∑ j, b.v y j, fun z => ?_⟩
    apply ext_inner_left ℝ
    intro x
    simp only [inner_sum, ← hv]
    rw [← inner_sum, ← inner_sum, total, total]

theorem block_iff (s : Bell E H) (b : Block E Y B) :
    Realizes s.A b ↔ Good b 1 := ⟨necessary s.ha, realize s⟩

def QuantumMix (s : Bell E H) (R : Readout I E Y B C) (P : C → ℝ) :=
  ∃ (Ω : Type u) (_ : Fintype Ω) (f : Ω → I) (w : Ω → ℝ) (b : Ω → Block E Y B),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, Realizes s.A (b j)) ∧
    ∀ c, P c = ∑ j, w j * entry R (f j) (b j) c

theorem quantum_iff [Fintype I] [Nonempty B] (s : Bell E H) (R : Readout I E Y B C)
    (P : C → ℝ) : QuantumMix s R P ↔ System R P := by
  rw [← mixture_iff]
  simp only [QuantumMix, Mixture, block_iff]

end CHSH.Quantum.Shared
