module

public import LeanSmallProblems.Erdos677.PellRunge

/-!
# 联立 Pell 式的共同平方类

用 Z = SX = RY − K 同时读取两个平方。在两个首项的乘积为非零平方
时，足够大的 Z 迫使两个归一化二次式相同。再利用对偶系数之间的等式。
-/

@[expose] public section
namespace Erdos677.PellJoint

open PellRunge

variable {a b c D J K L C n U V p q d S X R Y : ℤ}

/-- 配方变量从单独的 X 变为乘积 SX。 -/
theorem read_square (hs : a * (S ^ 2 - D * X ^ 2) + b * S * X = U)
    (hp : p = b ^ 2 + 4 * a ^ 2 * D) :
    (a * (S ^ 2 + D * X ^ 2)) ^ 2 = p * (S * X) ^ 2 - 2 * b * U * (S * X) + U ^ 2 := by
  rw [← hs, hp]
  ring

def limit (p q b c U V K : ℤ) :=
  cutoff (height (-2 * p * q * b * U) (p * q * U ^ 2)
    (2 * p ^ 2 * (q * K - c * V)) (p ^ 2 * (q * K ^ 2 - 2 * c * V * K + V ^ 2)))

/-- 对任意整数系数，不要求 S、R、U、V 同号。 -/
theorem joint (hs : a * (S ^ 2 - D * X ^ 2) + b * S * X = U)
    (hr : a * (R ^ 2 - D * Y ^ 2) + c * R * Y = V)
    (hk : R * Y - S * X = K)
    (hp : p = b ^ 2 + 4 * a ^ 2 * D) (hq : q = c ^ 2 + 4 * a ^ 2 * D)
    (hp0 : 0 < p) (hq0 : 0 < q) (hd : d ^ 2 = p * q)
    (ha : a ≠ 0) (hD : D ≠ 0) (hu : U ≠ 0)
    (hz : limit p q b c U V K < |S * X|) :
    q * b * U = p * (c * V - q * K) ∧ (q * U = p * V ∨ q * U = -(p * V)) := by
  have h1 : (d * (a * (S ^ 2 + D * X ^ 2))) ^ 2 =
      p ^ 2 * q * (S * X) ^ 2 + (-2 * p * q * b * U) * (S * X) + p * q * U ^ 2 := by
    rw [mul_pow, hd, read_square hs hp]
    ring
  have h2 : (p * (a * (R ^ 2 + D * Y ^ 2))) ^ 2 = p ^ 2 * q * (S * X) ^ 2 +
      2 * p ^ 2 * (q * K - c * V) * (S * X) + p ^ 2 * (q * K ^ 2 - 2 * c * V * K + V ^ 2) := by
    rw [mul_pow, read_square hr hq, show R * Y = S * X + K by omega]
    ring
  have hn : (-2 * p * q * b * U) ^ 2 ≠ 4 * (p ^ 2 * q) * (p * q * U ^ 2) := by
    apply sub_ne_zero.mp
    rw [show (-2 * p * q * b * U) ^ 2 - 4 * (p ^ 2 * q) * (p * q * U ^ 2) =
      -(16 * p ^ 2 * q ^ 2 * a ^ 2 * D * U ^ 2) by rw [hp]; ring]
    apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (by positivity) hD) (pow_ne_zero _ hu)
  obtain ⟨hB, hC⟩ := rigidity (by positivity) hn hz h1 h2
  have hb : q * b * U = p * (c * V - q * K) := by
    apply mul_left_cancel₀ (show 2 * p ≠ 0 by positivity)
    linear_combination - hB
  have hc : q * U ^ 2 = p * (q * K ^ 2 - 2 * c * V * K + V ^ 2) := by
    apply mul_left_cancel₀ hp0.ne'
    linear_combination hC
  refine ⟨hb, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  apply mul_left_cancel₀ (show 4 * a ^ 2 * D ≠ 0 from mul_ne_zero (by positivity) hD)
  linear_combination p * q * hc - (q * b * U + p * (c * V - q * K)) * hb -
    (q * U) ^ 2 * hp + (p * V) ^ 2 * hq

private theorem sign_cases (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hb : q * b * U = p * (c * V - q * K)) (he : q * U = p * V ∨ q * U = -(p * V)) :
    ((c - b) * U = p * K ∧ (c - b) * (V - U) = (q - p) * K) ∨
    ((c + b) * U = -(p * K) ∧ (c + b) * (V - U) = (q + p) * K) := by
  rcases he with h|h
  · have ht : (c - b) * U = p * K := by
      apply mul_left_cancel₀ hq0
      linear_combination c * h - hb
    refine Or.inl ⟨ht, ?_⟩
    apply mul_left_cancel₀ hp0
    linear_combination (q - p) * ht - (c - b) * h
  · have ht : (c + b) * U = -(p * K) := by
      apply mul_left_cancel₀ hq0
      linear_combination c * h + hb
    refine Or.inr ⟨ht, ?_⟩
    apply mul_left_cancel₀ hp0
    linear_combination (c + b) * h - (q + p) * ht

/-- 针对对偶格的系数，连同 L 一起确定两种可能的例外。 -/
theorem exceptions (hn : n ≠ 0) (hnC : n ≠ 5 * C) (hK : K ≠ 0)
    (hp : p = (5 * C * J + 3 * n * K) ^ 2 + 4 * (C * n) ^ 2 * D)
    (hq : q = (5 * C * J - 3 * n * K) ^ 2 + 4 * (C * n) ^ 2 * D)
    (hu : 2 * U = C * L - n * K * J - (5 * C * J + 3 * n * K) * K)
    (hv : 2 * V = C * L + n * K * J + (5 * C * J - 3 * n * K) * K)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hC : C ≠ 0)
    (hb : q * (5 * C * J + 3 * n * K) * U = p * ((5 * C * J - 3 * n * K) * V - q * K))
    (he : q * U = p * V ∨ q * U = -(p * V)) :
    (J = 0 ∧ 3 * L = -(4 * C * n * D)) ∨
    (J ≠ 0 ∧ 5 * C * J ^ 2 = 9 * n * K ^ 2 + 4 * C ^ 2 * n * D ∧ C * L = -(3 * n * K ^ 2)) := by
  have hdiff : V - U = (n + 5 * C) * K * J := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination hv - hu
  rcases sign_cases hp0 hq0 hb he with ⟨ht, hd⟩|⟨ht, hd⟩
  · rw [hp, hq, hdiff] at hd
    have hj : J = 0 := by
      apply mul_left_cancel₀ (show - 6 * n * K ^ 2 * (n - 5 * C) ≠ 0 from
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hn)
          (pow_ne_zero _ hK)) (sub_ne_zero.mpr hnC))
      linear_combination hd
    refine Or.inl ⟨hj, ?_⟩
    rw [hp, hj] at ht
    rw [hj] at hu
    apply mul_left_cancel₀ (show - (n * K * C) ≠ 0 from
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hn hK) hC))
    linear_combination ht + 3 * n * K * hu
  · have hj : J ≠ 0 := by
      intro hj
      rw [hj] at ht
      exact mul_ne_zero hp0 hK (by linear_combination ht)
    rw [hp, hq, hdiff] at hd
    have hD : 5 * C * J ^ 2 = 9 * n * K ^ 2 + 4 * C ^ 2 * n * D := by
      apply mul_left_cancel₀ (show 2 * n * K ≠ 0 from mul_ne_zero (mul_ne_zero (by decide) hn) hK)
      linear_combination hd
    refine Or.inr ⟨hj, hD, ?_⟩
    rw [hp] at ht
    apply mul_left_cancel₀ (show 5 * C * J ≠ 0 from mul_ne_zero (mul_ne_zero (by decide) hC) hj)
    linear_combination ht - 5 * C * J * hu + n * K * hD

end Erdos677.PellJoint
