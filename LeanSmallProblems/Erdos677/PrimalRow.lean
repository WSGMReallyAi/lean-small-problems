module

public import LeanSmallProblems.Erdos677.PrimalScale

/-!
# 统一的最短行估计

取 K = k²、V = lT²、E = T²/K。只用逐行的粗界，允许换格或更换解析估计。
整数点条件由 PrimalBound.integer_test 接入。
-/

@[expose] public section
namespace Erdos677.PrimalRow
open PrimalAxis PrimalBend PrimalBound
variable {C d n a b c N r x y T V E K l : ℝ}

theorem weight (hK : 1 ≤ K) (hC : |C| ≤ K) (hd : |d| ≤ 8 * K)
    (hr : |r| ≤ 4) (hf : 16 * K ^ 2 * |form a b c r| ≤ l)
    (he : |readError C a b N r| ≤ 12 * l) (hE : 1 ≤ E) (hv : K * E * l = V) :
    |d * traceError C a b c N r| * E ≤ 104 * V := by
  rw [abs_mul]
  have hh := PrimalScale.trace hK hC hr hf he
  calc
    _ ≤ 8 * K * (13 * l) * E := by gcongr
    _ = _ := by linear_combination 104 * hv

theorem shortest (hK : 1 ≤ K) (hC : |C| ≤ K)
    (hd : |d| ≤ 8 * K) (hn : |n| ≤ 8 * K) (hg : |n - d| ≤ 8 * K)
    (hE : 1 ≤ E) (hEK : E * K = T ^ 2) (hT : 2 ≤ T) (hKT : K ≤ T)
    (hl : 0 ≤ l) (hv : T ^ 2 * l = V)
    (hxy : T ^ 2 ≤ x * y) (hr : 1 ≤ r) (hr' : |r| ≤ 4)
    (hy : |y| ≤ 2 * T) (hδ : |r * y - x| * E ≤ 2 * T)
    (hf : 16 * K ^ 2 * |form a b c r| ≤ l) (hw : K * |bend d n a b r| ≤ 80 * V)
    (he : |readError C a b N r| ≤ 12 * l)
    (hb : K ^ 2 * |b| ≤ E * V) (hu : K ^ 2 * |a + c| ≤ E * V)
    (hw' : K ^ 2 * |a - c| ≤ E * V) (hN : |N| * K ≤ E * V)
    (hi : test C d n a b c N x y) : C ≤ 400 * T * (T ^ 2 * l) := by
  have hV₁ : 4 * l ≤ V := by
    rw [← hv]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hl
  have hV₂ : K * E * l = V := by rw [mul_comm K,hEK,hv]
  have ht := weight hK hC hd hr' hf he hE hV₂
  have ha := PrimalScale.angle hK hC hn hr' hf hw hV₁
  have h₄ := PrimalScale.fourth hK hC hd hn hr' hf hb hV₂
  obtain ⟨hz,hm,hw₂⟩ := PrimalScale.coeff hK hC hd hn hg hr' hb hu hw' hN
  rw [hv]
  exact PrimalBound.length hK hE hEK (by linarith) (by linarith) ((le_abs_self _).trans hC)
    hKT hxy hr hy hδ ht ha h₄ hz hm hw₂ hN hi

theorem product_limit {l₁ l₂ l₃ : ℝ} (hT : 0 < T) (hK : 0 < K) (hC : K ≤ 2 * C)
    (h₂ : 0 ≤ l₂) (h₃ : 0 ≤ l₃)
    (hmin : C ≤ 400 * T * (T ^ 2 * l₁))
    (hvol : l₁ * l₂ * l₃ * T ^ 4 < 10700 * K ^ 5) (hord : l₂ ≤ l₃) :
    T * l₂ ^ 2 < 8560000 * K ^ 4 := by
  apply lt_of_le_of_lt _ (minima hT hK hC h₂ h₃ hmin hvol)
  rw [sq]
  gcongr

end Erdos677.PrimalRow
