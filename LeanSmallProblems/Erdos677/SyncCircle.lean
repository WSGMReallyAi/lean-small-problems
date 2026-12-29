module

public import Mathlib

/-!
# 一个正无理数的某次幂有理时，同圆上存在不同的共轭根

用于同时排除两个极限量取有理值。
-/

@[expose] public section
namespace Erdos677.SyncCircle
open Polynomial

variable {x : ℝ} {k : ℕ} {u : ℚ} {z : ℂ}

lemma transfer (hc : IsConjRoot ℚ (x : ℂ) z) (p : ℚ[X]) (h : aeval x p = 0) :
    aeval z p = 0 := by
  have he : aeval (x : ℂ) p = 0 := by
    change aeval (IsScalarTower.toAlgHom ℚ ℝ ℂ x) p = 0
    rw [aeval_algHom_apply,h,map_zero]
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ (x : ℂ) he
  rw [hq,map_mul,hc.aeval_eq_zero,zero_mul]

lemma circle (hx : 0 < x) (hi : Irrational x) (hk : 0 < k) (hp : x ^ k = u) :
    ∃ z : ℂ, IsConjRoot ℚ (x : ℂ) z ∧ Complex.normSq z = x ^ 2 ∧ z.re < x := by
  have he : (x : ℂ) ^ k = u := by exact_mod_cast hp
  have hg : aeval (x : ℂ) (X ^ k - C u) = 0 := by simp [he]
  have ha : IsAlgebraic ℚ (x : ℂ) := ⟨_,X_pow_sub_C_ne_zero hk u,hg⟩
  have hs : IsSeparable ℚ (x : ℂ) := (minpoly.irreducible ha.isIntegral).separable
  have hn : (x : ℂ) ∉ (⊥ : Subalgebra ℚ ℂ) := by
    rintro ⟨q,hq⟩
    apply hi
    exact ⟨q,Complex.ofReal_injective (by simpa using hq)⟩
  obtain ⟨z,hne,hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hs
    (IsAlgClosed.splits _)).mp hn
  have hu := transfer hc (X ^ k - C u) (by simp [hp])
  have hz : z ^ k = u := by simpa [sub_eq_zero] using hu
  have hm : ‖z‖ = x := by
    have hh := congrArg (fun y : ℂ => ‖y‖) (hz.trans he.symm)
    simpa only [norm_pow, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,
      pow_left_inj₀ (norm_nonneg z) hx.le hk.ne'] using hh
  have hl : Complex.normSq z = x ^ 2 := by rw [Complex.normSq_eq_norm_sq,hm]
  refine ⟨z,hc,hl,lt_of_le_of_ne ((Complex.re_le_norm z).trans hm.le) ?_⟩
  intro hr
  apply hne
  rw [Complex.normSq_apply,hr] at hl
  apply Complex.ext
  · simpa using hr.symm
  · simp only [Complex.ofReal_im]
    nlinarith

lemma distance (hm : Complex.normSq z = x ^ 2) (a b : ℝ) :
    Complex.normSq ((b : ℂ) - (a : ℂ) * z) =
      (b - a * x) ^ 2 + 2 * a * b * (x - z.re) := by
  rw [Complex.normSq_apply] at hm
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.sub_im,Complex.mul_im]
  linear_combination a ^ 2 * hm

end Erdos677.SyncCircle
