module
public import LeanSmallProblems.CHSH.TripPositive

/-! # Comparing independent and matched overlaps gives a monogamy bound -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {w : I → ℝ} {U V : I → Op H} {δ : ℝ}

/-- All operators on the two sides may live on one space. Only the matched
pair at an atom has to commute. The cross comparison is a single scalar test. -/
def Overlap (w : I → ℝ) (U V : I → Op H) (δ : ℝ) : Prop :=
  ∀ v : H, ⟪v, v⟫ = 1 →
    ⟪total w U v, total w V v⟫ ≤ max 0 (matched w U V v) + 4 * δ

def errors (w : I → ℝ) (U : I → Op H) : Op H := total w (fun i => error (U i))

theorem errors_apply (W : Weights w) (v : H) :
    errors w U v = (2:ℝ)⁻¹ • ((3:ℝ) • v - total w U v) := by
  simp only [errors, total_apply, error_apply, smul_comm _ (2:ℝ)⁻¹,
    ← Finset.smul_sum]
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, W.mass]

theorem errors_score (W : Weights w) {v : H} (hv : ⟪v, v⟫ = 1) :
    ⟪v, errors w U v⟫ = (3 - ⟪v, total w U v⟫) / 2 := by
  rw [errors_apply W, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hv]
  ring

theorem errors_diag (W : Weights w) {v : H} (hv : ⟪v, v⟫ = 1) :
    matched w (fun i => error (U i)) (fun i => error (V i)) v =
      (⟪v, errors w U v⟫ + ⟪v, errors w V v⟫) / 2 - 3 / 4 + matched w U V v / 4 := by
  unfold matched errors
  simp only [total_score, error_pair, hv]
  have e : (3:ℝ) / 4 = ∑ i, w i * (1 / 4) := by rw [← sum_mul, W.mass]; norm_num
  rw [e, ← sum_add_distrib, sum_div, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem errors_mix (W : Weights w) {v : H} (hv : ⟪v, v⟫ = 1) :
    ⟪errors w U v, errors w V v⟫ =
      3 * (⟪v, errors w U v⟫ + ⟪v, errors w V v⟫) / 2 - 9 / 4 +
        ⟪total w U v, total w V v⟫ / 4 := by
  simp only [errors_apply W, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_comm v (total w U v), hv]
  ring

theorem compare_scalar {m n c z r s : ℝ} (hz : 0 ≤ z)
    (he : z = (m + n) / 2 - 3 / 4 + r / 4)
    (hi : c = 3 * (m + n) / 2 - 9 / 4 + s / 4)
    (h : s ≤ max 0 r + 4 * δ) :
    c ≤ m + n - 3 / 2 + z + δ + extra m n := by
  have hp : 0 ≤ extra m n := le_max_left _ _
  have hq : m + n - 3 / 2 ≤ extra m n := le_max_right _ _
  rcases le_total 0 r with hr|hr
  · rw [max_eq_right hr] at h
    linarith only [he, hi, h, hp]
  · rw [max_eq_left hr] at h
    linarith only [hi, h, hz, hp, hq]

theorem overlap_certificate (W : Weights w)
    (A : ∀ i, Observable (U i)) (B : ∀ i, Observable (V i))
    (h : ∀ i, Function.Commute (U i) (V i)) (hd : 0 ≤ δ)
    (C : Overlap w U V δ) : Certificate (errors w U) (errors w V) δ := by
  have pos (v : H) : 0 ≤ matched w (fun i => error (U i)) (fun i => error (V i)) v :=
    sum_nonneg fun i _ => mul_nonneg (W.nonneg i) (error_product (A i) (B i) (h i) v)
  refine of_comparison hd W (fun i => error_effect (A i)) (fun i => error_effect (B i))
    pos ?_
  intro v hv
  exact compare_scalar (pos v) (errors_diag W hv) (errors_mix W hv) (C v hv)

theorem overlap_bound (W : Weights w)
    (A : ∀ i, Observable (U i)) (B : ∀ i, Observable (V i))
    (h : ∀ i, Function.Commute (U i) (V i)) (hd : 0 ≤ δ)
    (C : Overlap w U V δ) {v : H} (hv : ⟪v, v⟫ = 1) :
    floorAt δ ≤ loss ((3 - ⟪v, total w U v⟫) / 2) ((3 - ⟪v, total w V v⟫) / 2) := by
  have e := (overlap_certificate W A B h hd C).result v hv
  rwa [errors_score W hv, errors_score W hv] at e

end CHSH.Trip
