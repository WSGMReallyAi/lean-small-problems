module

public import LeanSmallProblems.Erdos677.PrimalField
public import LeanSmallProblems.Erdos677.PrimalError
public import LeanSmallProblems.Erdos677.PrimalKernel

/-!
# 任意规范化整数行的代数次数增益

输入中心误差和三个线性坐标的界。由互反式、同模长共轭根、
整结式推出带端点的幂界。共同因子可以在应用前任意约去。
-/

@[expose] public section
namespace Erdos677.PrimalGain
open Polynomial PrimalTrace PrimalAxis PrimalBend

theorem axes {C d n a b c N x y : ℤ}
    (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2)
    (hq : quad C d n a b c N = 0) :
    ∃ u j h : ℤ, left C d n a c N = C * u ∧ mid C d b = C * j ∧
    right C d n a c N = C * h ∧ ¬(u * y - j * x = 0 ∧ j * y - h * x = 0) := by
  obtain ⟨u,j,h,hu,hj,hh⟩ := primitive hq
  refine ⟨u,j,h,hu,hj,hh,?_⟩
  rintro ⟨h₁,h₂⟩
  apply PrimalKernel.off_cone hC hd hn hg (by norm_num) hx hy hdif hs hrow hN _ _ hq
  · unfold first
    rw [hu,hj, mul_assoc,mul_assoc,← mul_sub,h₁,mul_zero]
  · unfold second
    rw [hj,hh,mul_assoc,mul_assoc,← mul_sub,h₂,mul_zero]

theorem real_norm (B D E : ℤ) (t : ℝ) :
    ‖reciprocal (B : ℂ) D E (t : ℂ)‖ = |reciprocal (B : ℝ) D E t| := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  unfold reciprocal
  push_cast
  rfl

theorem direction {f : ℤ[X]} {C u j h x y D E : ℤ} {K T Z t : ℝ}
    (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (he : 3 ≤ f.natDegree)
    (horbit : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖ ∧ ‖z‖ ≤ 4)
    (ha : ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ 4 ^ f.natDegree)
    (ht : (t : ℂ) ∈ (f.map (Int.castRingHom ℂ)).roots) (hk : K ≤ 16 ^ f.natDegree)
    (hD : D = u * y - j * x) (hE : E = j * y - h * x) (hne : ¬(D = 0 ∧ E = 0))
    (hT : 0 < T) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hC : |(C : ℝ)| ≤ K)
    (hy : T ≤ y) (hy' : |(y : ℝ)| ≤ 2 * T) (hd₁ : |(D : ℝ)| ≤ Z) (hd₂ : |(E : ℝ)| ≤ Z)
    (hj : K * |(j : ℝ)| ≤ T * Z / 8) (hh : K * |(h : ℝ)| ≤ T * Z / 8)
    (hδ : T * |t * y - x| ≤ 2 * K)
    (hw : T ^ 3 * |defect (u : ℝ) j h t| ≤ K * Z)
    (hc : T ^ 2 * |C * (t ^ 2 - 1) - 6 * t * y * (t * y - x)| ≤ 16 * K ^ 2) :
    T ≤ (2048 * Z) ^ f.natDegree := by
  have hp : (D : ℝ) = u * (y : ℝ) - j * (x : ℝ) := by exact_mod_cast hD
  have hq : (E : ℝ) = j * (y : ℝ) - h * (x : ℝ) := by exact_mod_cast hE
  have hr := PrimalError.size hT hK hZ hy hd₁ hd₂ hj hh hp hq
  have hb := PrimalError.error_control hT hZ hy hd₂ hh hδ hq
  have ht' : |t| ≤ 4 := by simpa using (horbit t ht).2
  have hs := PrimalError.small hT hK hZ ht' hy' hd₁ hd₂ hr hδ hb hw hc hp hq
  apply PrimalField.height (B := C * det u j h) hi he horbit ha ht hK hk hZ hne
  · rw [Complex.norm_intCast,Int.cast_mul,abs_mul]
    unfold det at *
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hC (abs_nonneg
      ((u : ℝ) * h - (j : ℝ) ^ 2)),sq_nonneg Z]
  · rwa [Complex.norm_intCast]
  · rwa [Complex.norm_intCast]
  · rw [real_norm]
    unfold det
    push_cast
    exact hs

end Erdos677.PrimalGain
