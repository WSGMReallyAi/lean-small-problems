module
public import LeanSmallProblems.CHSH.SharedBoxRow

/-! # Explicit perturbation budgets and local prices

The abstract normed space is centered at the local point, so the witness
is linear. The unit body C also permits independent marginal constraints. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BoxPrice

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L C : Set E} {f : E →ₗ[ℝ] ℝ} {H ρ : ℝ}

def radii (L C : Set E) (P : E) :=
  {d : ℝ | 0 ≤ d ∧ ∃ Q ∈ L, ∃ W ∈ C, P = Q + d • W}

/-- Uniform distance formula on a closed ball. The supporting half-space
is assumed exact within the fourfold ball. -/
theorem local_price (hL : ∀ Q ∈ L, f Q ≤ 0)
    (hflat : ∀ Q, ‖Q‖ ≤ 4 * ρ → f Q ≤ 0 → Q ∈ L)
    (hC : ∀ W ∈ C, ‖W‖ ≤ 1)
    (hprice : IsGreatest (f '' C) H) (hH : 0 < H)
    (hfull : ∀ U, f U ≤ 3 * H * ‖U‖)
    {P : E} (hp : ‖P‖ ≤ ρ) :
    IsLeast (radii L C P) (max (f P) 0 / H) := by
  let d := max (f P) 0 / H
  have hd : 0 ≤ d := div_nonneg (le_max_right _ _) hH.le
  have he : d * H = max (f P) 0 := div_mul_cancel₀ _ hH.ne'
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hp
  have hbound : d ≤ 3 * ρ := by
    apply (mul_le_mul_iff_left₀ hH).mp
    rw [he]
    exact max_le (by nlinarith [hfull P]) (by positivity)
  obtain ⟨W,hw,hw'⟩ := hprice.1
  constructor
  · refine ⟨hd, P - d • W, hflat _ ?_ ?_, W, hw, (sub_add_cancel P (d • W)).symm⟩
    · apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
      linarith [mul_le_mul_of_nonneg_left (hC _ hw) hd]
    rw [map_sub, map_smul, smul_eq_mul, hw', he]
    exact sub_nonpos.mpr (le_max_left _ _)
  rintro a ⟨ha,Q,hq,U,hu,hp'⟩
  have hu' := hprice.2 (show f U ∈ f '' C from ⟨_,hu,rfl⟩)
  rw [div_le_iff₀ hH, hp', map_add, map_smul, smul_eq_mul]
  exact max_le (by linarith [mul_le_mul_of_nonneg_left hu' ha, hL Q hq]) (by positivity)

theorem common_ray (hL : ∀ Q ∈ L, f Q ≤ 0)
    (hflat : ∀ Q, ‖Q‖ ≤ 4 * ρ → f Q ≤ 0 → Q ∈ L)
    (hC : ∀ W ∈ C, ‖W‖ ≤ 1)
    (hprice : IsGreatest (f '' C) H) (hH : 0 < H)
    (hfull : ∀ U, f U ≤ 3 * H * ‖U‖)
    {U : E} (hu : ‖U‖ ≤ 1) (hg : 0 ≤ f U)
    {d : ℝ} (hd : 0 ≤ d) (hr : d ≤ ρ) :
    IsLeast (radii L C (d • U)) (d * f U / H) := by
  have hdp : ‖d • U‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    exact (mul_le_of_le_one_right hd hu).trans hr
  simpa only [map_smul, smul_eq_mul, max_eq_left (mul_nonneg hd hg)] using
    local_price hL hflat hC hprice hH hfull hdp

end Tube

def step : ℝ := 1 / 32
def speed : ℝ := step / (2 * (1 + step ^ 2))

theorem rotate {t σ : ℝ} (h : |σ| ≤ 1) :
    ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 +
    (σ * (2 * t) / (1 + t ^ 2)) ^ 2 ≤ 1 := by
  have h1 : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg t)]

theorem score_control {r l u g : ℝ}
    (hl : 1 ≤ l) (hu : 0 < u) (hg : |g| ≤ 4 * u)
    (hr : |r| ≤ 16 * l * step * (8 * u)) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ r + l * (8 * u) * σ = g := by
  have h0 : 0 < l * (8 * u) := by nlinarith
  refine ⟨(g - r) / (l * (8 * u)), ?_, ?_⟩
  · rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, one_mul]
    unfold step at hr
    exact (abs_sub _ _).trans (by nlinarith)
  rw [mul_div_cancel₀ _ h0.ne']
  ring

theorem word_budget {Z u : ℝ} (hz : 0 < Z)
    (h : u ≤ 1 / (16384 * Z)) :
    55 * u + 16 * (8 * u / speed) / 2 ≤ 1 / (2 * Z) := by
  unfold speed step
  field_simp at h ⊢
  nlinarith

theorem local_budget {n Z K t : ℝ} (hn : 2 ≤ n) (hz : 0 < Z) (hk : 0 < K)
    (ht : 0 ≤ t) (h : t ≤ 1 / (128 * n * Z * K)) :
    3 * (8 * (n + 1) * K * t) ≤ 1 / (2 * Z) := by
  have h0 : 0 < n := by linarith
  field_simp at h ⊢
  linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ Z * K * t)]

end CHSH.Quantum.Shared.BoxPrice
