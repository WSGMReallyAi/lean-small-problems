module
public import LeanSmallProblems.CHSH.TripCertificate

/-! # The variance of a coupling of two families of effects -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]

structure Effect (P : Op H) : Prop where
  symm : ∀ v w, ⟪P v, w⟫ = ⟪v, P w⟫
  square : ∀ v, ⟪P v, P v⟫ ≤ ⟪v, P v⟫

/-- The list of atoms can be any finite coupling. Both total error
operators use the same weights. -/
structure Weights (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 3

def total (w : I → ℝ) (P : I → Op H) : Op H := ∑ i, w i • P i

def matched (w : I → ℝ) (P Q : I → Op H) (v : H) :=
  ∑ i, w i * ⟪P i v, Q i v⟫

variable {w : I → ℝ} {P Q : I → Op H}

theorem total_apply (v : H) : total w P v = ∑ i, w i • P i v := by
  simp only [total, LinearMap.sum_apply, LinearMap.smul_apply]

theorem total_score (v : H) : ⟪v, total w P v⟫ = ∑ i, w i * ⟪v, P i v⟫ := by
  simp only [total_apply, inner_sum, real_inner_smul_right]

theorem variance (W : Weights w) (x : I → H) (y : H) (he : y = ∑ i, w i • x i) :
    ⟪y, y⟫ ≤ 3 * ∑ i, w i * ⟪x i, x i⟫ := by
  have aux (i : I) :
      w i * (6 * ⟪y, x i⟫ - ⟪y, y⟫) ≤ 9 * (w i * ⟪x i, x i⟫) := by
    have h : 0 ≤ ⟪y - (3:ℝ) • x i, y - (3:ℝ) • x i⟫ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm y (x i)] at h
    linarith only [mul_nonneg (W.nonneg i) h]
  have h := sum_le_sum (s := univ) (fun i _ => aux i)
  have e : ∑ i, w i * ⟪y, x i⟫ = ⟪y, y⟫ := by
    simpa only [inner_sum, real_inner_smul_right] using (congrArg (fun v => ⟪y, v⟫) he).symm
  simp only [mul_sub, ← mul_assoc, mul_comm (w _) 6] at h
  simp only [mul_assoc, sum_sub_distrib, ← mul_sum, ← sum_mul, W.mass, e] at h
  linarith only [h]

theorem total_bounded (W : Weights w) (A : ∀ i, Effect (P i)) :
    Bounded (total w P) where
  symm v u := by
    simp only [total_apply, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right]
    exact sum_congr rfl (fun i _ => by rw [(A i).symm])
  square v := by
    refine le_trans (variance W (fun i => P i v) _ (total_apply v)) ?_
    rw [total_score]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((A i).square v) (W.nonneg i))
      (by norm_num)

theorem variance_errors (W : Weights w) (A : ∀ i, Effect (P i)) (B : ∀ i, Effect (Q i))
    (v : H) (t : ℝ) :
    ⟪t • total w P v - total w Q v, t • total w P v - total w Q v⟫ ≤
    3 * (t ^ 2 * ⟪v, total w P v⟫ + ⟪v, total w Q v⟫ - 2 * t * matched w P Q v) := by
  have h : t • total w P v - total w Q v = ∑ i, w i • (t • P i v - Q i v) := by
    simp only [total_apply, Finset.smul_sum, smul_sub, sum_sub_distrib, smul_comm t]
  refine le_trans (variance W _ _ h) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp only [total_score, matched, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (P i v) (Q i v)]
  linarith only [mul_le_mul_of_nonneg_left ((A i).square v)
    (mul_nonneg (W.nonneg i) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left ((B i).square v) (W.nonneg i)]

theorem matched_sq (W : Weights w) (A : ∀ i, Effect (P i)) (B : ∀ i, Effect (Q i))
    (v : H) : matched w P Q v ^ 2 ≤ ⟪v, total w P v⟫ * ⟪v, total w Q v⟫ := by
  have h (t : ℝ) : 0 ≤ ⟪v, total w P v⟫ * (t * t) + ( - 2 * matched w P Q v) * t +
      ⟪v, total w Q v⟫ := by
    linarith only [le_trans real_inner_self_nonneg (variance_errors W A B v t)]
  have d := discrim_le_zero h
  unfold discrim at d
  linarith only [d]

/-- A single aggregate comparison can replace all pairwise operator relations. -/
def Comparison (w : I → ℝ) (P Q : I → Op H) (δ : ℝ) :=
  ∀ v : H, ⟪v, v⟫ = 1 → ⟪total w P v, total w Q v⟫ ≤
    ⟪v, total w P v⟫ + ⟪v, total w Q v⟫ - 3 / 2 + matched w P Q v + δ +
      extra ⟪v, total w P v⟫ ⟪v, total w Q v⟫

theorem of_comparison {δ : ℝ} (hd : 0 ≤ δ)
    (W : Weights w) (A : ∀ i, Effect (P i)) (B : ∀ i, Effect (Q i))
    (pos : ∀ v : H, 0 ≤ matched w P Q v) (C : Comparison w P Q δ) :
    Certificate (total w P) (total w Q) δ :=
  ⟨total_bounded W A, total_bounded W B, hd, fun v hv =>
    ⟨_, pos v, matched_sq W A B v, C v hv, fun t _ => variance_errors W A B v t⟩⟩

end CHSH.Trip
