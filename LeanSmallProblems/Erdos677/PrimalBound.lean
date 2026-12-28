module

public import LeanSmallProblems.Erdos677.PrimalDivisor
public import LeanSmallProblems.Erdos677.PrimalEstimate

/-! # 从一个真实中心和一个非零行推出长度下界 -/

@[expose] public section
namespace Erdos677.PrimalBound
open PrimalAxis PrimalBend
variable {C d n a b c N x y r T V E K : ℝ}

theorem cone_short (hT : 0 < T) (hV : 0 ≤ V) (hs : 400 * T * V < T)
    (h : |quad C d n a b c N| ≤ 30000 * V ^ 2) : |quad C d n a b c N| < 1 := by
  have h₁ : 400 * V < 1 := by
    apply lt_of_mul_lt_mul_left _ hT.le
    linarith
  nlinarith [sq_nonneg V]

theorem product_small (hK : 1 ≤ K) (hE : 1 ≤ E) (hEK : E * K = T ^ 2)
    (hT : 0 < T) (hV : 0 ≤ V) (hs : 400 * T * V < K)
    (hm : |mid C d b| ≤ 50 * E * V) (hN : |N| * K ≤ E * V) :
    |N * mid C d b| < T ^ 2 := by
  have h₁ : 400 * (E * V) < T := by
    have ht := mul_lt_mul_of_pos_left hs (by linarith : 0 < E)
    apply lt_of_mul_lt_mul_left _ hT.le
    nlinarith only [ht,hEK]
  have h₂ := mul_le_mul (PrimalEstimate.unscale hK hN) hm (abs_nonneg _) (by positivity)
  rw [abs_mul]
  apply lt_of_le_of_lt h₂
  nlinarith [pow_lt_pow_left₀ h₁ (by positivity) (by decide : (2 : ℕ) ≠ 0), sq_nonneg (E * V)]

def test (C d n a b c N x y : ℝ) : Prop :=
    1 ≤ |quad C d n a b c N| ∨ C ≤ |first C d n a b c N x y| ∨
    C ≤ |second C d n a b c N x y| ∨ x * y ≤ |N * mid C d b|

theorem integer_test {C d n a b c N x y : ℤ}
    (hC : C ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) (hg : n - d ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (hdif : x ^ 2 - y ^ 2 ≠ 0)
    (hs : 2 * C - 3 * (x ^ 2 + y ^ 2) ≠ 0)
    (hrow : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (hN : N = a * x ^ 2 + b * x * y + c * y ^ 2) :
    test C d n a b c N x y := by
  have ht := PrimalDivisor.obstruction hC hd hn hg hx hy hdif hs hrow hN
  unfold test
  unfold quad first second left right mid at *
  exact_mod_cast ht

theorem length (hK : 1 ≤ K) (hE : 1 ≤ E) (hEK : E * K = T ^ 2)
    (hT : 0 < T) (hV : 0 ≤ V) (hCK : C ≤ K) (hKT : K ≤ T)
    (hxy : T ^ 2 ≤ x * y) (hr : 1 ≤ r) (hy : |y| ≤ 2 * T) (hδ : |r * y - x| * E ≤ 2 * T)
    (ht : |d * traceError C a b c N r| * E ≤ 104 * V)
    (hf : |tilt C d n a b c r| ≤ 81 * V)
    (ha : |8 * d * n * C ^ 2 * b * r * form a b c r| ≤ 2048 * V ^ 2)
    (hz : |4 * r * ((n - d) * C * (a + c) + 3 * d * N)| ≤ 640 * E * V)
    (hm : |mid C d b| ≤ 50 * E * V) (hw : |right C d n a c N| ≤ 50 * E * V)
    (hN : |N| * K ≤ E * V) (h : test C d n a b c N x y) :
    C ≤ 400 * T * V := by
  by_contra! hs
  have hs' := hs.trans_le hCK
  have h₁ := cone_short hT hV (hs'.trans_le hKT) (PrimalEstimate.square hE hV hr ht hf ha hz)
  obtain ⟨h₂,h₃⟩ := PrimalEstimate.pair hE hT hr hy hδ ht hf hm hw
  have h₄ := product_small hK hE hEK hT hV hs' hm hN
  have h₅ := mul_nonneg hT.le hV
  rcases h with h|h|h|h <;> linarith

theorem minima {l₁ l₂ l₃ : ℝ} (hT : 0 < T) (hK : 0 < K) (hC : K ≤ 2 * C)
    (h₂ : 0 ≤ l₂) (h₃ : 0 ≤ l₃)
    (hmin : C ≤ 400 * T * (T ^ 2 * l₁))
    (hvol : l₁ * l₂ * l₃ * T ^ 4 < 10700 * K ^ 5) :
    T * (l₂ * l₃) < 8560000 * K ^ 4 := by
  apply lt_of_mul_lt_mul_left _ hK.le
  have ht := mul_le_mul_of_nonneg_right hmin (show 0 ≤ T * (l₂ * l₃) by positivity)
  have hc := mul_le_mul_of_nonneg_right hC (show 0 ≤ T * (l₂ * l₃) by positivity)
  linarith only [ht,hc,hvol]

end Erdos677.PrimalBound
