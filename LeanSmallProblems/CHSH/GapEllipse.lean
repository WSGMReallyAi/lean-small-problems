module
public import LeanSmallProblems.CHSH.GapWorst

/-! # A closed perspective ellipse with affine tests and a constructive inverse -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Gap

/-- This formulation includes c = 0 and c = 1 without divisions.
Each support test is affine in the three parameters. -/
structure Oval (c p q : ℝ) : Prop where
  c0 : 0 ≤ c
  c1 : c ≤ 1
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  bound : ∀ a b : ℝ, 2 * (a * p + b * q) ≤ 1 + a ^ 2 * c + b ^ 2 * (1 - c)

variable {c p q : ℝ}

namespace Oval

theorem triangle (h : Oval c p q) : p + q ≤ 1 := by linarith [h.bound 1 1]

theorem flip (h : Oval c p q) : Oval (1 - c) q p :=
  ⟨sub_nonneg.mpr h.c1,sub_le_self _ h.c0,h.q0,h.p0,fun a b => by linarith [h.bound b a]⟩

theorem first (h : Oval c p q) : p ^ 2 ≤ c := by
  rcases h.p0.eq_or_lt with h0 | hp
  · simpa [← h0] using h.c0
  have hu := h.bound (1 / p) 0
  rw [one_div, inv_mul_cancel₀ hp.ne', inv_pow] at hu
  have hb : 1 ≤ (p ^ 2)⁻¹ * c := by linarith
  simpa only [mul_one] using (le_inv_mul_iff₀ (sq_pos_of_pos hp)).mp hb

theorem second (h : Oval c p q) : q ^ 2 ≤ 1 - c := h.flip.first

theorem budget (h : Oval c p q) : p ^ 2 / c + q ^ 2 / (1 - c) ≤ 1 := by
  have part (u v : ℝ) : u / v * u = u ^ 2 / v ∧ (u / v) ^ 2 * v = u ^ 2 / v := by
    by_cases hv : v = 0
    · simp [hv]
    constructor <;> field_simp
  have hu := h.bound (p / c) (q / (1 - c))
  rw [(part _ _).1, (part _ _).1, (part _ _).2, (part _ _).2] at hu
  linarith

theorem ratio {t v : ℝ} (ht : 0 ≤ v) (hv : t ^ 2 ≤ v) :
    √v * (t / √v) = t ∧ (t / √v) ^ 2 = t ^ 2 / v := by
  constructor
  · rcases ht.eq_or_lt with hg | hg
    · subst v
      have h : t = 0 := by nlinarith [sq_nonneg t]
      simp [h]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hg).ne'
  rw [div_pow, Real.sq_sqrt ht]

theorem normalize (h : Oval c p q) :
    √c * (p / √c) = p ∧ √(1 - c) * (q / √(1 - c)) = q ∧
      (p / √c) ^ 2 + (q / √(1 - c)) ^ 2 ≤ 1 := by
  obtain ⟨hp,ha⟩ := ratio h.c0 h.first
  obtain ⟨hq,hb⟩ := ratio (sub_nonneg.mpr h.c1) h.second
  exact ⟨hp,hq, by rw [ha, hb]; exact h.budget⟩

theorem drop (h : Oval c p q) {u v : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hu : u ≤ p) (hv : v ≤ q) : Oval c u v := by
  refine ⟨h.c0,h.c1,u0,v0,fun a b => ?_⟩
  have hs := h.bound |a| |b|
  rw [sq_abs,sq_abs] at hs
  apply le_trans _ hs
  have h1 := mul_le_mul (le_abs_self a) hu u0 (abs_nonneg _)
  have h2 := mul_le_mul (le_abs_self b) hv v0 (abs_nonneg _)
  linarith

theorem normalized (h0 : 0 ≤ c) (h1 : c ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {u v : ℝ} (he : u ^ 2 + v ^ 2 ≤ 1)
    (hu : √c * u = p) (hv : √(1 - c) * v = q) : Oval c p q := by
  refine ⟨h0,h1,hp,hq,fun a b => ?_⟩
  rw [← hu,← hv]
  have g := add_nonneg (sq_nonneg (a * √c - u)) (sq_nonneg (b * √(1 - c) - v))
  simp only [sub_sq, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.mpr h1)] at g
  linarith

theorem iff_ratios (h0 : 0 ≤ c) (h1 : c ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Oval c p q ↔ p ^ 2 ≤ c ∧ q ^ 2 ≤ 1 - c ∧ p ^ 2 / c + q ^ 2 / (1 - c) ≤ 1 := by
  refine ⟨fun h => ⟨h.first,h.second,h.budget⟩, ?_⟩
  rintro ⟨hP,hQ,h⟩
  obtain ⟨u,hu⟩ := ratio h0 hP
  obtain ⟨v,hv⟩ := ratio (sub_nonneg.mpr h1) hQ
  exact normalized h0 h1 hp hq (by rw [hu,hv]; exact h) u v

theorem interior (h0 : 0 < c) (h1 : c < 1) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Oval c p q ↔ (1 - c) * p ^ 2 + c * q ^ 2 ≤ c * (1 - c) := by
  have hr := sub_pos.mpr h1
  have he : p ^ 2 / c + q ^ 2 / (1 - c) ≤ 1 ↔
      (1 - c) * p ^ 2 + c * q ^ 2 ≤ c * (1 - c) := by
    field_simp
  rw [iff_ratios h0.le h1.le hp hq, he]
  constructor
  · exact fun h => h.2.2
  intro h
  exact ⟨le_of_mul_le_mul_left (by linarith [mul_nonneg h0.le (sq_nonneg q)]) hr,
    le_of_mul_le_mul_left (by linarith [mul_nonneg hr.le (sq_nonneg p)]) h0,h⟩

theorem segment {d r s u v : ℝ} (h : Oval c p q) (k : Oval d r s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u + v = 1) :
    Oval (u * c + v * d) (u * p + v * r) (u * q + v * s) := by
  refine ⟨add_nonneg (mul_nonneg hu h.c0) (mul_nonneg hv k.c0), ?_,
    add_nonneg (mul_nonneg hu h.p0) (mul_nonneg hv k.p0),
    add_nonneg (mul_nonneg hu h.q0) (mul_nonneg hv k.q0),fun a b => ?_⟩
  · nlinarith [h.c1,k.c1]
  have h1 := mul_le_mul_of_nonneg_left (h.bound a b) hu
  have h2 := mul_le_mul_of_nonneg_left (k.bound a b) hv
  linear_combination h1 + h2 + (1 + b ^ 2) * he

end Oval

end CHSH.Gap
