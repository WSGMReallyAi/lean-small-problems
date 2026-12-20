module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # The Gram test for a common Maxwell profile -/
@[expose] public section
noncomputable section
namespace RotationGramLift
open scoped RealInnerProductSpace

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mean (a : I → V) (p : I → ℝ) : V := ∑ i, p i • a i

def Test (a : I → V) (p : I → ℝ) (s : ℝ) : Prop :=
  ∀ i, ∑ j, p j * ⟪a i, a j⟫ = s

theorem rows (a : I → V) (p : I → ℝ) (s : ℝ) :
    Test a p s ↔ ∀ i, ⟪a i, mean a p⟫ = s := by
  simp only [Test, mean, inner_sum, real_inner_smul_right]

theorem average {a : I → V} {p : I → ℝ} {s : ℝ} (h : Test a p s)
    {q : I → ℝ} (hq : ∑ i, q i = 1) : ⟪mean a q, mean a p⟫ = s := by
  unfold mean at *
  rw [sum_inner]
  simp_rw [real_inner_smul_left]
  have hh := (rows a p s).mp h
  unfold mean at hh
  simp_rw [hh, ← Finset.sum_mul, hq, one_mul]

theorem test_iff {a : I → V} {p : I → ℝ} (hp : ∑ i, p i = 1)
    {b : ℝ} (hb : 0 < b) :
    Test a p (b ^ 2) ↔
      ∃ e : V, ‖e‖ = 1 ∧ mean a p = b • e ∧ ∀ i, ⟪a i, e⟫ = b := by
  constructor
  · intro h
    have hn := average h hp
    rw [real_inner_self_eq_norm_sq] at hn
    have hm : ‖mean a p‖ = b := by nlinarith [norm_nonneg (mean a p)]
    refine ⟨b⁻¹ • mean a p, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), hm, inv_mul_cancel₀ hb.ne']
    · rw [smul_inv_smul₀ hb.ne']
    intro i
    rw [real_inner_smul_right, (rows a p _).mp h i]
    field_simp
  rintro ⟨e, _, he, h⟩
  apply (rows _ _ _).mpr
  intro i
  rw [he, real_inner_smul_right, h, sq]

theorem unique_mean {a : I → V} {p q : I → ℝ} {s t : ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (h : Test a p s) (k : Test a q t) : s = t ∧ mean a p = mean a q := by
  have hst := average h hq
  rw [real_inner_comm, average k hp] at hst
  refine ⟨hst.symm, sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_)⟩
  rw [inner_sub_left, inner_sub_right, inner_sub_right, average h hp,
    average h hq, average k hp, average k hq]
  ring

theorem stress {c : I → ℝ} (hc : ∑ i, c i ^ 2 = 1) (T : ℝ) :
    ∑ i, c i ^ 2 * T = T := by rw [← Finset.sum_mul, hc, one_mul]

theorem source (a : I → V) (c : I → ℝ) {b : ℝ} {e : V}
    (h : mean a (fun i => c i ^ 2) = b • e) (T : ℝ) :
    ∑ i, (c i ^ 2 * T) • a i = (b * T) • e := by
  rw [mul_comm b, mul_smul, ← h, mean, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, mul_smul]

theorem constant_rows {a : I → V} {s : ℝ}
    (h : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → Test a p s) (i j : I) :
    a i = a j := by
  classical
  let p (k l : I) : ℝ := if l = k then 1 else 0
  have hp : ∀ k, ∑ l, p k l = 1 := by simp [p]
  have ht (k : I) := h (p k) (by intro l; unfold p; split <;> norm_num) (hp k)
  have he := (unique_mean (hp i) (hp j) (ht i) (ht j)).2
  simpa [mean, p] using he

theorem recovery (a : I → V) (w f : I → ℝ) {d M : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hm : 0 ≤ M) (hf : ∀ i, |f i| ≤ M)
    (hk : ∀ i, ∑ j, w j * |⟪a i, a j⟫| ≤ d) :
    ‖∑ i, (w i * f i) • a i‖ ^ 2 ≤ (∑ i, w i) * d * M ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ j, (w j * |⟪a i, a j⟫|) * (w i * M ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [real_inner_smul_right]
      apply (le_abs_self _).trans
      simp only [abs_mul, abs_of_nonneg (hw i), abs_of_nonneg (hw j)]
      calc
        _ ≤ w i * M * (w j * M * |⟪a i, a j⟫|) := by
          have := hw i
          have := hw j
          gcongr <;> apply hf
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right (hk i) (mul_nonneg (hw i) (sq_nonneg M))
      convert h using 1
      ring

end RotationGramLift
