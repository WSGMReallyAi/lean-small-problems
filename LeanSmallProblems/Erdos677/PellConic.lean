module

public import LeanSmallProblems.Erdos677.PellJoint

/-!
# 从重合的平方读数降到有理二次曲线

P 和 T 已同除 2aD，g = 2aU/p。η 允许有符号，两根可以异号。
-/

@[expose] public section
namespace Erdos677.PellConic

variable {b c p δ η r g ε P T X Y : ℚ}

/-- 消去两条方程共用的 P 和 T，不需除以 c − ηb。 -/
theorem eliminate (hδ : δ ≠ 0) (hp : p = b ^ 2 + δ) (hq : p * η ^ 2 = c ^ 2 + δ)
    (hr : δ * r = p * η - b * c) (hP : δ * P ^ 2 = p * (δ * T ^ 2 + g ^ 2))
    {x y : ℚ} (hx : x = P + b * T) (hy : y = η * P + c * T) :
    x ^ 2 + y ^ 2 - 2 * r * x * y = (1 - r ^ 2) * g ^ 2 := by
  have he : p * (y - η * x) ^ 2 - (c * x - b * y) ^ 2 = -(c - η * b) ^ 2 * p * g ^ 2 / δ := by
    rw [hx, hy]
    apply (eq_div_iff hδ).mpr
    linear_combination - (c - η * b) ^ 2 * hP
  have hcoef : (δ * r) ^ 2 - δ ^ 2 = p * (c - η * b) ^ 2 := by
    rw [hr]
    linear_combination δ * hq + (p * η ^ 2 - c ^ 2) * hp
  apply mul_left_cancel₀ (pow_ne_zero 2 hδ)
  have hmul := (eq_div_iff hδ).mp he
  linear_combination hmul - δ * y ^ 2 * hp - δ * x ^ 2 * hq - 2 * δ * x * y * hr + g ^ 2 * hcoef

/-- X、Y 非零时直接读出有理斜率 l。 -/
theorem conic (hε : ε ^ 2 = 1) (hX : X ≠ 0) (hY : Y ≠ 0)
    (he : (X ^ 2 + g) ^ 2 + (Y ^ 2 + ε * g) ^ 2 - 2 * r * (X ^ 2 + g) * (Y ^ 2 + ε * g) =
      (1 - r ^ 2) * g ^ 2) :
    ∃ l : ℚ, 2 * l ^ 2 = r + ε ∧ Y ^ 2 + ε * X ^ 2 - 2 * l * X * Y = 2 * g * (l ^ 2 - ε) := by
  let l := (Y ^ 2 + ε * X ^ 2 + g * (ε - r)) / (2 * X * Y)
  have hl : 2 * l * X * Y = Y ^ 2 + ε * X ^ 2 + g * (ε - r) := by
    unfold l
    field_simp
  have hm : 2 * l ^ 2 = r + ε := by
    apply mul_left_cancel₀ (show 2 * X ^ 2 * Y ^ 2 ≠ 0 by positivity)
    linear_combination (2 * l * X * Y + (Y ^ 2 + ε * X ^ 2 + g * (ε - r))) * hl + he +
      (X ^ 4 + 2 * g * X ^ 2) * hε
  refine ⟨l, hm, ?_⟩
  linear_combination - hl - g * hm


/-- 有理斜率满足的无根式等式。 -/
theorem trace_eq (hδ : δ ≠ 0) (hp : p = b ^ 2 + δ) (hq : p * η ^ 2 = c ^ 2 + δ)
    (hr : δ * r = p * η - b * c) :
    δ * (r ^ 2 - 1) + 2 * b * c * r = b ^ 2 + c ^ 2 := by
  apply mul_left_cancel₀ hδ
  linear_combination (δ * r + b * c + p * η) * hr + p * hq + (c ^ 2 + δ) * hp

/-- 负号分支上同一个等式同时限制斜率和 D 的符号。 -/
theorem negative {l C n D J K : ℚ}
    (hC : C ≠ 0) (hD : 5 * C * J ^ 2 = 9 * n * K ^ 2 + 4 * C ^ 2 * n * D)
    (he : 4 * (C * n) ^ 2 * D * ((2 * l ^ 2 + 1) ^ 2 - 1) +
      2 * (5 * C * J + 3 * n * K) * (5 * C * J - 3 * n * K) * (2 * l ^ 2 + 1) =
      (5 * C * J + 3 * n * K) ^ 2 + (5 * C * J - 3 * n * K) ^ 2) :
    9 * n ^ 2 * K ^ 2 * (l ^ 2 + 1) ^ 2 =
      5 * C * J ^ 2 * l ^ 2 * (n * (l ^ 2 + 1) + 5 * C) ∧
    4 * C * n ^ 2 * D * (l ^ 2 + 1) ^ 2 =
      5 * J ^ 2 * ((n - 5 * C) * l ^ 2 + n) := by
  constructor
  · linear_combination -he / 4 - n * l ^ 2 * (l ^ 2 + 1) * hD
  · apply mul_left_cancel₀ hC
    linear_combination he / 4 - n * (l ^ 2 + 1) * hD


/-- 正号分支的中心修正恰好抵消一阶项，w 表示 ξ 的倒数。 -/
theorem center_cancel {ξ w C : ℝ} (hw : ξ * w = 1) :
    let l := (ξ + w) / 2
    let M := C * (ξ - w) / 6
    2 * (ξ - l) * M = 2 * C / 3 * (l ^ 2 - 1) := by
  dsimp only
  linear_combination -2 * C / 3 * hw

end Erdos677.PellConic
