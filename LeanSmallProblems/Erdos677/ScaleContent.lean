module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# 整系数多项式代换的内容与本原部分

模每个素数后仍为非常数多项式，恰好保证代换保留所有整式的内容。
这里考察形式多项式，不能用有限域上的值函数替代。
-/

@[expose] public section
open Polynomial
namespace Erdos677.ScaleContent

/-- 所有素数处的形式约化均有正次数。 -/
def NonconstantMod (U : ℤ[X]) : Prop :=
  ∀ p : ℕ, p.Prime → 0 < (U.map (Int.castRingHom (ZMod p))).natDegree

/-- 模数整除内容等价于多项式逐项约化为零。 -/
theorem dvd_content_iff_map_zero (p : ℕ) (G : ℤ[X]) :
    (p : ℤ) ∣ G.content ↔ G.map (Int.castRingHom (ZMod p)) = 0 := by
  rw [dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext i
    rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)
  · intro h i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change Int.castRingHom (ZMod p) (G.coeff i) = 0
    rw [← coeff_map, h, coeff_zero]

/-- 在每个素数处约化后均不为零恰好是本原性。 -/
theorem primitive_iff (G : ℤ[X]) :
    G.IsPrimitive ↔ ∀ p : ℕ, p.Prime → G.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  constructor
  · intro h p hp hz
    have hd := (dvd_content_iff_map_zero p G).mpr hz
    rw [h.content_eq_one] at hd
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    exact hp.not_dvd_one (by simpa using h')
  · intro h
    rw [isPrimitive_iff_content_eq_one, ← normalize_content, normalize_eq_one,
      Int.isUnit_iff_natAbs_eq]
    by_contra he
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    apply h p hp
    rw [← dvd_content_iff_map_zero, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hd

/-- 保持各素数处非常数的代换保持本原性。 -/
theorem primitive_comp {U G : ℤ[X]} (hu : NonconstantMod U) (hg : G.IsPrimitive) :
    (G.comp U).IsPrimitive := by
  rw [primitive_iff]
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.map_comp]
  intro hz
  rcases comp_eq_zero_iff.mp hz with h | ⟨_,h⟩
  · exact (primitive_iff G).mp hg p hp h
  · have h' := hu p hp
    rw [h, natDegree_C] at h'
    exact (lt_irrefl _) h'

/-- 代换保留全部内容，包括零多项式。 -/
theorem content_comp {U : ℤ[X]} (hu : NonconstantMod U) (G : ℤ[X]) :
    (G.comp U).content = G.content := by
  conv_lhs => rw [G.eq_C_content_mul_primPart]
  rw [mul_comp, C_comp, content_mul, content_C, normalize_content,
    (primitive_comp hu G.isPrimitive_primPart).content_eq_one, mul_one]

/-- 反向只需测试一条首一线性式。 -/
theorem nonconstantMod_of_test {U : ℤ[X]}
    (h : (U - C (U.coeff 0)).content = 1) : NonconstantMod U := by
  intro p hp
  have hn := (primitive_iff _).mp (isPrimitive_iff_content_eq_one.mpr h) p hp
  by_contra h0
  have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
  rw [coeff_map] at hc
  rw [Polynomial.map_sub, map_C, hc, sub_self] at hn
  exact hn rfl

/-- 对所有整式保内容的充要条件。 -/
theorem content_comp_iff (U : ℤ[X]) :
    (∀ G : ℤ[X], (G.comp U).content = G.content) ↔ NonconstantMod U := by
  constructor
  · intro h
    apply nonconstantMod_of_test
    have hy := h (X - C (U.coeff 0))
    rw [sub_comp, X_comp, C_comp, (monic_X_sub_C _).isPrimitive.content_eq_one] at hy
    exact hy
  · exact fun hu G => content_comp hu G

/-- 非零输入时本原化与代换可交换。 -/
theorem primPart_comp {U G : ℤ[X]} (hu : NonconstantMod U) (hg : G ≠ 0) :
    (G.comp U).primPart = G.primPart.comp U := by
  have hn : C G.content ≠ (0 : ℤ[X]) :=
    C_ne_zero.mpr (mt content_eq_zero_iff.mp hg)
  apply mul_left_cancel₀ hn
  conv_lhs => rw [← content_comp hu G, ← eq_C_content_mul_primPart]
  conv_lhs => rw [G.eq_C_content_mul_primPart, mul_comp, C_comp]

/-- 非零幂的本原部分。 -/
theorem primPart_power {R : ℤ[X]} (e : ℕ) (hr : R ^ e ≠ 0) :
    (R ^ e).primPart = R.primPart ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (isPrimitive_iff_content_eq_one.mpr content_one).primPart_eq
  | succ e ih =>
    rw [pow_succ] at hr
    rw [pow_succ, primPart_mul hr, ih (left_ne_zero_of_mul hr), pow_succ]

/-- 原始分解与本原化代换后的精确分解。 -/
theorem factor_comp {U G R Q : ℤ[X]} {e : ℕ}
    (hu : NonconstantMod U) (hg : G ≠ 0) (hf : G.comp U = R ^ e * Q) :
    G.primPart.comp U = R.primPart ^ e * Q.primPart := by
  have hn : R ^ e * Q ≠ 0 := by
    rw [← hf, ne_eq, ← content_eq_zero_iff, content_comp hu, content_eq_zero_iff]
    exact hg
  rw [← primPart_comp hu hg, hf, primPart_mul hn, primPart_power e (left_ne_zero_of_mul hn)]

/-- 在代换将 0 送到 1 时，归一化后的整数值分解没有额外乘数。 -/
theorem factor_eval {U G R Q : ℤ[X]} {e : ℕ}
    (hu : NonconstantMod U) (h0 : U.eval 0 = 1) (hg : G ≠ 0)
    (hf : G.comp U = R ^ e * Q) :
    G.primPart.eval 1 = R.primPart.eval 0 ^ e * Q.primPart.eval 0 := by
  have h := congrArg (Polynomial.eval (0 : ℤ)) (factor_comp hu hg hf)
  rwa [eval_comp, h0, eval_mul, eval_pow] at h

/-- 各斜率的最大公因数为一时，平移并放大得到的乘积在每个素数处仍为非常数。 -/
theorem nonconstantMod_prod {ι : Type*} (s : Finset ι) (r : ι → ℤ)
    (hr : s.gcd r = 1) : NonconstantMod (∏ i ∈ s, (1 + C (r i) * X)) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  have hi : ∃ i ∈ s, ¬ (p : ℤ) ∣ r i := by
    by_contra! h
    have hd : (p : ℤ) ∣ s.gcd r := Finset.dvd_gcd_iff.mpr h
    rw [hr] at hd
    exact hp.not_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  obtain ⟨i,hs,hi⟩ := hi
  let a : ι → ZMod p := fun j => (r j : ZMod p)
  have hai : a i ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  let F : ι → (ZMod p)[X] := fun j => 1 + C (a j) * X
  have hn : (∏ j ∈ s, F j) ≠ 0 := by
    intro he
    have hv := congrArg (Polynomial.eval (0 : ZMod p)) he
    simp [eval_prod, F] at hv
  have hcoeff : (F i).coeff 1 ≠ 0 := by simp [F, coeff_one, hai]
  have hd := natDegree_le_of_dvd (Finset.dvd_prod_of_mem F hs) hn
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X]
  exact (le_natDegree_of_ne_zero hcoeff).trans hd

end Erdos677.ScaleContent
