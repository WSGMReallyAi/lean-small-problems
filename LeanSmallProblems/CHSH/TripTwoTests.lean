module
public import LeanSmallProblems.CHSH.TripOverlap

/-! # A second route to the certificate, via two different variance inequalities -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {w : I → ℝ} {U V : I → Op H} {δ : ℝ}

/-- An aggregate operator budget. This condition only sees the two averaged
operators and can hold when the matched-overlap comparison fails. -/
def Budget (w : I → ℝ) (U V : I → Op H) (δ : ℝ) : Prop :=
  ∀ v : H, ⟪v, v⟫ = 1 → ∀ t : ℝ, 0 < t →
    t ^ 2 * ⟪total w U v, total w U v⟫ + ⟪total w V v, total w V v⟫ +
      4 * t * ⟪total w U v, total w V v⟫ ≤ 9 * (t ^ 2 + 1) + 24 * t * δ

theorem budget_errors (W : Weights w) (K : Budget w U V δ)
    {v : H} (hv : ⟪v, v⟫ = 1) {t : ℝ} (ht : 0 < t) :
    ⟪t • errors w U v - errors w V v, t • errors w U v - errors w V v⟫ ≤
      3 * (t ^ 2 * ⟪v, errors w U v⟫ + ⟪v, errors w V v⟫ -
        2 * t * (⟪errors w U v, errors w V v⟫ - ⟪v, errors w U v⟫ -
          ⟪v, errors w V v⟫ + 3 / 2 - δ)) := by
  simp only [errors_apply W, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v (total w U v),
    real_inner_comm v (total w V v), real_inner_comm (total w U v) (total w V v), hv]
  linarith only [K v hv t ht]

theorem two_tests {M N : Op H} (hM : Bounded M) (hN : Bounded N) (hd : 0 ≤ δ)
    (zero : ∀ v : H, ⟪v, v⟫ = 1 → ∀ t : ℝ, 0 < t →
      ⟪t • M v - N v, t • M v - N v⟫ ≤ 3 * (t ^ 2 * ⟪v, M v⟫ + ⟪v, N v⟫))
    (mix : ∀ v : H, ⟪v, v⟫ = 1 → ∀ t : ℝ, 0 < t →
      ⟪t • M v - N v, t • M v - N v⟫ ≤
      3 * (t ^ 2 * ⟪v, M v⟫ + ⟪v, N v⟫ -
        2 * t * (⟪M v, N v⟫ - ⟪v, M v⟫ - ⟪v, N v⟫ + 3 / 2 - δ))) :
    Certificate M N δ := by
  refine ⟨hM, hN, hd, ?_⟩
  intro v hv
  let z := max 0 (⟪M v, N v⟫ - ⟪v, M v⟫ - ⟪v, N v⟫ + 3 / 2 - δ)
  have hz : 0 ≤ z := le_max_left _ _
  have h (t : ℝ) (ht : 0 < t) :
      ⟪t • M v - N v, t • M v - N v⟫ ≤ 3 * (t ^ 2 * ⟪v, M v⟫ + ⟪v, N v⟫ - 2 * t * z) := by
    unfold z
    rcases le_total 0 (⟪M v, N v⟫ - ⟪v, M v⟫ - ⟪v, N v⟫ + 3 / 2 - δ) with hle|hle
    · rw [max_eq_right hle]
      exact mix v hv t ht
    · rw [max_eq_left hle, mul_zero, sub_zero]
      exact zero v hv t ht
  refine ⟨z, hz, ?_, ?_, h⟩
  · have f (t : ℝ) : 0 ≤ ⟪v, M v⟫ * (t * t) + ( - 2 * z) * t + ⟪v, N v⟫ := by
      rcases le_or_gt t 0 with ht|ht
      · linarith only [hN.nonneg v, mul_nonneg (hM.nonneg v) (sq_nonneg t),
          mul_nonpos_of_nonneg_of_nonpos hz ht]
      linarith only [le_trans real_inner_self_nonneg (h t ht)]
    have e := discrim_le_zero f
    unfold discrim at e
    linarith only [e]
  · have hle : ⟪M v, N v⟫ - ⟪v, M v⟫ - ⟪v, N v⟫ + 3 / 2 - δ ≤ z := le_max_right _ _
    have hp : 0 ≤ extra ⟪v, M v⟫ ⟪v, N v⟫ := le_max_left _ _
    linarith only [hle, hp]

theorem budget_certificate (W : Weights w)
    (A : ∀ i, Observable (U i)) (B : ∀ i, Observable (V i))
    (h : ∀ i, Function.Commute (U i) (V i)) (hd : 0 ≤ δ) (K : Budget w U V δ) :
    Certificate (errors w U) (errors w V) δ := by
  refine two_tests (total_bounded W (fun i => error_effect (A i)))
    (total_bounded W (fun i => error_effect (B i))) hd ?_
    (fun _ hv _ ht => budget_errors W K hv ht)
  intro v _ t ht
  have hp : 0 ≤ matched w (fun i => error (U i)) (fun i => error (V i)) v :=
    sum_nonneg fun i _ => mul_nonneg (W.nonneg i) (error_product (A i) (B i) (h i) v)
  exact le_trans (variance_errors W (fun i => error_effect (A i))
    (fun i => error_effect (B i)) v t) (mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (by positivity) hp)) (by norm_num))

theorem budget_bound (W : Weights w)
    (A : ∀ i, Observable (U i)) (B : ∀ i, Observable (V i))
    (h : ∀ i, Function.Commute (U i) (V i)) (hd : 0 ≤ δ)
    (K : Budget w U V δ) {v : H} (hv : ⟪v, v⟫ = 1) :
    floorAt δ ≤ loss ((3 - ⟪v, total w U v⟫) / 2) ((3 - ⟪v, total w V v⟫) / 2) := by
  have e := (budget_certificate W A B h hd K).result v hv
  rwa [errors_score W hv, errors_score W hv] at e

end CHSH.Trip
