module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import LeanSmallProblems.BlackHoles.RotationFlowComparison

/-! # Direct minimization with slice-dependent recovery of the boundary data -/
@[expose] public section
noncomputable section
namespace RotationDirect
open Set Filter Topology
open scoped RealInnerProductSpace

open MeasureTheory
/-- Trace bound from an integrated reciprocal weight. Covers singular endpoints. -/
theorem trace_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d w : Ω → ℝ) (hw : ∀ᵐ x ∂μ, 0 < w x) (hd : Integrable d μ)
    (hi : Integrable (fun x => (w x)⁻¹) μ)
    (hc : Integrable (fun x => w x * d x ^ 2) μ)
    (A : ℝ) (ha : 0 < A) (hb : (∫ x, (w x)⁻¹ ∂μ) ≤ A) :
    (∫ x, d x ∂μ) ^ 2 ≤ A * ∫ x, w x * d x ^ 2 ∂μ := by
  let b := ∫ x, d x ∂μ
  have h := integral_mono_ae (hd.const_mul (2 * A * b))
    ((hc.const_mul (A ^ 2)).add (hi.const_mul (b ^ 2))) (by
      filter_upwards [hw] with x hx
      change 2 * A * b * d x ≤ A ^ 2 * (w x * d x ^ 2) + b ^ 2 * (w x)⁻¹
      field_simp
      nlinarith [sq_nonneg (A * w x * d x - b)])
  simp only [Pi.add_apply, integral_add (hc.const_mul _) (hi.const_mul _),
    integral_const_mul] at h
  have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg b)
  apply le_of_mul_le_mul_left _ ha
  change A * b ^ 2 ≤ _
  dsimp [b] at *
  nlinarith

theorem charge_slice {ι : Type*} [Fintype ι] (Q C : ι → ℝ) (A B : ℝ)
    (ha : 0 ≤ A) (h : ∀ i, (2 * Q i) ^ 2 ≤ A * C i)
    (ht : ∑ i, C i ≤ B) : 4 * (∑ i, Q i ^ 2) ≤ A * B := by
  apply le_trans _ (mul_le_mul_of_nonneg_left ht ha)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [h i]

/-- First pass to a subsequence on a good slice. Then take its trace. -/
theorem preserve {V : Type*} [NormedAddCommGroup V] (f : ℕ → ℕ → V) (g : ℕ → V)
    (p : V) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ t, Tendsto (fun j => f j t) atTop (𝓝 (g t)))
    (hb : ∀ j t, ‖f j t - p‖ ≤ a t) : Tendsto g atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ ha
  intro t
  rw [dist_eq_norm]
  exact le_of_tendsto ((hf t).sub_const p).norm (Eventually.of_forall fun j => hb j t)

theorem tail (k t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-2 * t + k * Real.sqrt t) ≤ Real.exp (k ^ 2 / 4) * Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_nonneg (2 * Real.sqrt t - k), Real.sq_sqrt ht]

/-- Uniform exponential trace control for the twist, including its mixed term. -/
theorem mixed {d c a b t : ℝ}
    (hd : |d| ≤ a * t ^ 2) (hc : |c| ≤ b * t * (b * t)) :
    |d + 4 * c| ≤ (a + 4 * b ^ 2) * t ^ 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- Weak lower bound from a single dual test at the limit. -/
theorem lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℕ → H) (v : H) (e : ℕ → ℝ) (b : ℝ)
    (hf : Tendsto (fun j => ⟪f j, v⟫) atTop (𝓝 ⟪v, v⟫))
    (he : Tendsto e atTop (𝓝 b)) (h : ∀ j, ‖f j‖ ^ 2 ≤ e j) : ‖v‖ ^ 2 ≤ b := by
  have hh : 2 * ⟪v, v⟫ - ‖v‖ ^ 2 ≤ b := by
    apply le_of_tendsto_of_tendsto ((hf.const_mul 2).sub_const _) he
    refine Eventually.of_forall fun j => ?_
    have hj := sq_nonneg ‖f j - v‖
    rw [norm_sub_sq_real] at hj
    linarith [h j]
  rw [real_inner_self_eq_norm_sq] at hh
  linarith

/-- No convexity, differentiability or invertible Hessian is needed. -/
theorem attain {X : Type*} (S : Set X) (E : X → ℝ) (ref : X) (hr : ref ∈ S)
    (hn : ∀ x ∈ S, 0 ≤ E x)
    (compact : ∀ u : ℕ → X, (∀ j, u j ∈ S) → (∀ j, E (u j) ≤ E (u 0)) →
      ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ b, Tendsto (fun j => E (u (φ j))) atTop (𝓝 b) → E x ≤ b) :
    ∃ x ∈ S, E x ≤ E ref ∧ ∀ y ∈ S, E x ≤ E y := by
  have hl : BddBelow (E '' S) := ⟨0, by rintro _ ⟨x,hx,rfl⟩; exact hn x hx⟩
  obtain ⟨v,hv,ht,hi⟩ := exists_seq_tendsto_sInf (show (E '' S).Nonempty from
    ⟨E ref,ref,hr,rfl⟩) hl
  choose u hu he using hi
  obtain ⟨x,hx,φ,hφ,h⟩ := compact u hu (fun j => by rw [he, he]; exact hv (Nat.zero_le j))
  have hb := h (sInf (E '' S)) (by simp_rw [he]; exact ht.comp hφ.tendsto_atTop)
  have ha (y) (hy : y ∈ S) := hb.trans (csInf_le hl ⟨y,hy,rfl⟩)
  exact ⟨x,hx,ha ref hr,ha⟩

/-- A test configuration for any number of charges. -/
theorem pilot {ι : Type*} [Fintype ι] (Q : ι → ℝ) (J h : ℝ) (hh : 0 < h) :
    0 ≤ (∑ i, 2 * Q i ^ 2 / h) + 4 * J ^ 2 / h ^ 3 ∧
    (∑ i, 2 * Q i ^ 2 / h) + 4 * J ^ 2 / h ^ 3 =
      (2 * (∑ i, Q i ^ 2) + 4 * (J / h) ^ 2) / h := by
  constructor
  · positivity
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

end RotationDirect
