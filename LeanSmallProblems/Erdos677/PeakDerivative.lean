module

public import LeanSmallProblems.Erdos677.ScaleDerivative
public import Mathlib

/-!
# 共用整数的余因子和与导数平方

只要求长度与每个余因子都整除同一个 M，余因子和与 M 互素。
不预设间距、顺序或两组导数之间的互素性。
-/

@[expose] public section
namespace Erdos677.PeakDerivative
open Polynomial Finset ScaleContent

variable {ι : Type*} {s : Finset ι} {r : ι → ℕ} {M : ℕ}

noncomputable def form (s : Finset ι) (r : ι → ℕ) : ℤ[X] :=
  ∏ i ∈ s, (1 + C (r i : ℤ) * X)

theorem at_zero (s : Finset ι) (r : ι → ℕ) :
    (form s r).derivative.eval 0 = ↑(∑ i ∈ s, r i) := by
  classical
  simp [form, derivative_prod_finset, eval_finsetSum, eval_prod]

theorem at_top (hs : s.Nonempty) (r : ι → ℕ) :
    (form s r).derivative.coeff (s.card - 1) = ↑((∏ i ∈ s, r i) * s.card) := by
  have h : (form s r).coeff s.card = ↑(∏ i ∈ s, r i) := by
    have hh := coeff_prod_of_natDegree_le s (fun i => (1 + C (r i : ℤ) * X)) 1
      (fun _ _ => (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
    simpa [form, coeff_one] using hh
  rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (card_pos.mpr hs), h, Nat.cast_mul]

/-- 导数的常数项和最高次系数互素，故整个导数本原。 -/
theorem primitive (hs : s.Nonempty) (hk : s.card ∣ M)
    (hr : ∀ i ∈ s, r i ∣ M) (hu : (∑ i ∈ s, r i).Coprime M) :
    (form s r).derivative.IsPrimitive := by
  have hc : (∑ i ∈ s, r i).Coprime ((∏ i ∈ s, r i) * s.card) :=
    (Nat.Coprime.prod_right fun i hi => hu.of_dvd dvd_rfl (hr i hi)).mul_right
      (hu.of_dvd dvd_rfl hk)
  have ha := content_dvd_coeff (p := (form s r).derivative) 0
  have hb := content_dvd_coeff (p := (form s r).derivative) (s.card - 1)
  rw [coeff_zero_eq_eval_zero, at_zero, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at ha
  rw [at_top hs, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hb
  rw [isPrimitive_iff_content_eq_one, ← normalize_content, normalize_eq_one,
    Int.isUnit_iff_natAbs_eq]
  exact (hc.of_dvd ha dvd_rfl).eq_one_of_dvd hb

theorem good_reduction {U : ℤ[X]} (hp : U.derivative.IsPrimitive) :
    NonconstantMod U := by
  intro p h
  have hn := (ScaleContent.primitive_iff U.derivative).mp hp p h
  by_contra! hz
  rw [← derivative_map, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz), derivative_C] at hn
  exact hn rfl

/-- 给定临界值的复合分解，归一化后仍保留完整余因子和的平方。 -/
theorem square (hs : s.Nonempty) (hk : s.card ∣ M)
    (hr : ∀ i ∈ s, r i ∣ M) (hu : (∑ i ∈ s, r i).Coprime M)
    {G J : ℤ[X]} (hg : G ≠ 0) (hf : G.comp (form s r) = (form s r).derivative ^ 2 * J) :
    (↑(∑ i ∈ s, r i) : ℤ) ^ 2 ∣ G.primPart.eval 1 := by
  have hp := primitive hs hk hr hu
  have h0 : (form s r).eval 0 = 1 := by simp [form, eval_prod]
  rw [factor_eval (good_reduction hp) h0 hg hf, hp.primPart_eq, at_zero]
  exact dvd_mul_right _ _

/-- 同一整数上的两份平方合并。原始多项式须已按该整数缩放。 -/
theorem combine {G J : ℤ[X]} {a b : ℤ} (hg : G ≠ 0) (hj : J ≠ 0)
    (ha : a ^ 2 ∣ G.primPart.eval 1) (hb : b ^ 2 ∣ J.primPart.eval 1) :
    (a * b) ^ 2 ∣ (G * J).primPart.eval 1 := by
  rw [primPart_mul (mul_ne_zero hg hj), eval_mul, mul_pow]
  exact mul_dvd_mul ha hb

end Erdos677.PeakDerivative
