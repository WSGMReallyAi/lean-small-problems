module

public import LeanSmallProblems.CHSH.SpinProduct

/-! # A fifth-power operational stability theorem and tenth-power geometric stability -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Error

universe u v l i j
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type j} {n : J → E} {δ : ℝ}

lemma estimates {w L d D : ℝ} (hd : 0 ≤ δ)
    (lo : 0 ≤ w) (le : w ≤ L) (hi : L ≤ 1) (top : d ≤ 2) (one : D ≤ 1)
    (gain : L ^ 6 * w ^ 4 ≤ 293601280 * δ)
    (geom : d ≤ √2 * (2 * w + 11 * δ ^ ((4 : ℝ)⁻¹))) (move : D ≤ 8 * d * L) :
    w ^ 10 ≤ 293601280 * δ ∧ d ≤ 22 * δ ^ ((10 : ℝ)⁻¹) ∧
    D ≤ 1200 * δ ^ ((5 : ℝ)⁻¹) := by
  have lp := lo.trans le
  have power : w ^ 10 ≤ 293601280 * δ := by
    rw [show w ^ 10 = w ^ 6 * w ^ 4 by ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lo le 6) (by positivity)).trans gain
  let t := δ ^ ((5 : ℝ)⁻¹)
  let x := δ ^ ((4 : ℝ)⁻¹)
  let z := δ ^ ((10 : ℝ)⁻¹)
  have tp : 0 ≤ t := by unfold t; positivity
  have xp : 0 ≤ x := by unfold x; positivity
  have zp : 0 ≤ z := by unfold z; positivity
  have ts : t ^ 5 = δ := Real.rpow_inv_natCast_pow hd (by decide : (5 : ℕ) ≠ 0)
  have xs : x ^ 4 = δ := Real.rpow_inv_natCast_pow hd (by decide : (4 : ℕ) ≠ 0)
  have zs : z ^ 10 = δ := Real.rpow_inv_natCast_pow hd (by decide : (10 : ℕ) ≠ 0)
  have sr : √2 ≤ 10 / 7 := by rw [Real.sqrt_le_iff]; norm_num
  change d ≤ √2 * (2 * w + 11 * x) at geom
  have upper : d ≤ 10 / 7 * (2 * w + 11 * x) :=
    geom.trans (mul_le_mul_of_nonneg_right sr (by positivity))
  refine ⟨power, ?_, ?_⟩
  · change d ≤ 22 * z
    by_cases big : 1 / 11 ≤ z
    · linarith
    have wz : w ≤ 71 / 10 * z := by
      by_contra! bad
      have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (10 : ℕ) ≠ 0)
      rw [mul_pow, zs] at h
      linarith only [h, power, hd]
    have xz : x ≤ z ^ 2 := by
      by_contra! bad
      have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (4 : ℕ) ≠ 0)
      rw [← pow_mul, xs, ← zs] at h
      exact h.not_ge (pow_le_pow_of_le_one zp (by linarith) (by decide))
    nlinarith
  change D ≤ 1200 * t
  by_cases big : 1 / 256 ≤ t
  · linarith
  have wt : L * w ≤ 50 * t := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (5 : ℕ) ≠ 0)
    rw [mul_pow, ts, mul_pow] at h
    linarith only [h, hd, gain, mul_le_mul_of_nonneg_left le
      (show 0 ≤ L ^ 5 * w ^ 4 by positivity)]
  have xt : x ≤ t / 4 := by
    by_contra! bad
    have h := pow_lt_pow_left₀ bad (by positivity) (by decide : (4 : ℕ) ≠ 0)
    rw [xs, ← ts] at h
    linarith only [h, mul_le_mul_of_nonneg_left (le_of_not_ge big) (pow_nonneg tp 4)]
  linarith only [tp, move, wt, mul_le_mul_of_nonneg_left upper lp,
    (mul_le_of_le_one_left xp hi).trans xt]

theorem stability (unit : ∀ i, ⟪n i, n i⟫ = 1) :
    spread n ^ 6 * width n ^ 4 ≤ 293601280 * localError n ∧
    width n ^ 10 ≤ 293601280 * localError n ∧
    distance n ≤ 22 * localError n ^ ((10 : ℝ)⁻¹) ∧
    worst.{u,v,l,i,j} n ≤ 1200 * localError n ^ ((5 : ℝ)⁻¹) := by
  obtain ⟨⟨hd, hd'⟩, best⟩ := local_optimum unit
  obtain ⟨lo, le, hi, move, gain⟩ := product.{u,v,l,i,j} unit best.1.2 hd
  have glb := dist_glb unit
  exact ⟨gain, estimates hd lo le hi
    (glb.1 ⟨by norm_num, exact_two unit⟩) (worst_optimum unit).1.2 gain
    (distance_bound unit hd hd' best.1.2) move⟩

theorem from_four (unit : ∀ i, ⟪n i, n i⟫ = 1) {ε : ℝ} (he : 0 ≤ ε)
    (tests : FourNear n ((ε / 1200) ^ 5)) : Guarantee.{u,v,l,i} n ε := by
  have le : localError n ≤ (ε / 1200) ^ 5 :=
    (local_optimum unit).2.2 ⟨by positivity, tests⟩
  have low := (local_optimum unit).1.1
  have h := Real.rpow_le_rpow low le (by norm_num : (0:ℝ) ≤ (5 : ℝ)⁻¹)
  rw [show ((5:ℝ)⁻¹) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
  intro K I f o t ht
  apply ((worst_optimum.{u,v,l,i,j} unit).2.1.2 K I f o t ht).mono
  linarith only [(Coherent.stability.{u,v,l,i,j} unit).2.2.2, h]

end CHSH.Quantum.Coherent
