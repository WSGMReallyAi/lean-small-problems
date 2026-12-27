module

public import LeanSmallProblems.Erdos677.RayBend

/-!
# 对偶向量的联立 Pell 型方程与八次消元

从任意整数对偶向量出发，先证明两个半整数公式都给出整数，再用系数间的
等式约去消元时的公因子 a。整个过程不要求混合项 H 非零。
-/

@[expose] public section
namespace Erdos677.DualPell

variable {C n D K J L R S X Y a b c U V : ℤ}

/-- 两个二次型的相减关系，其中 K 可以为零。 -/
theorem dual_identity (C u v Q X Y : ℤ) :
    let D := u * Q - v ^ 2
    let K := u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2
    let J := C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)
    let R := u * Y - v * X
    let S := v * Y - Q * X
    R * Y - S * X = K ∧
      C * (R ^ 2 - S ^ 2 + D * (X ^ 2 - Y ^ 2)) - 3 * K * (R * Y + S * X) = K * J := by
  dsimp only
  constructor <;> ring

/-- U、V 由小整数唯一确定。末式将用来从消元式中提出因子 a。 -/
theorem split (hk : R * Y - S * X = K)
    (hj : C * (R ^ 2 - S ^ 2 + D * (X ^ 2 - Y ^ 2)) - 3 * K * (R * Y + S * X) = K * J)
    (hl : 5 * J * (R * Y + S * X) + n * (R ^ 2 + S ^ 2 - D * (X ^ 2 + Y ^ 2)) = L) :
    let a := C * n
    let b := 5 * C * J + 3 * n * K
    let c := 5 * C * J - 3 * n * K
    ∃ U V : ℤ, 2 * U = C * L - n * K * J - b * K ∧
      2 * V = C * L + n * K * J + c * K ∧
      a * (S ^ 2 - D * X ^ 2) + b * S * X = U ∧
      a * (R ^ 2 - D * Y ^ 2) + c * R * Y = V ∧
      b * c * K - b * V + c * U = -(a * K * (3 * L + 5 * J ^ 2)) := by
  intro a b c
  let U := a * (S ^ 2 - D * X ^ 2) + b * S * X
  let V := a * (R ^ 2 - D * Y ^ 2) + c * R * Y
  have hu : 2 * U = C * L - n * K * J - b * K := by
    dsimp only [U,a,b]
    linear_combination C * hl - n * hj - (5 * C * J + 3 * n * K) * hk
  have hv : 2 * V = C * L + n * K * J + c * K := by
    dsimp only [V,a,c]
    linear_combination C * hl + n * hj + (5 * C * J - 3 * n * K) * hk
  refine ⟨U,V,hu,hv,rfl,rfl,?_⟩
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  dsimp only [a,b,c] at hu hv ⊢
  linear_combination (5 * C * J - 3 * n * K) * hu - (5 * C * J + 3 * n * K) * hv

/-- 配方后的方程与原方程等价。 -/
theorem pell_iff (ha : a ≠ 0) :
    a * (S ^ 2 - D * X ^ 2) + b * S * X = U ↔
      (2 * a * S + b * X) ^ 2 - (b ^ 2 + 4 * a ^ 2 * D) * X ^ 2 = 4 * a * U := by
  rw [show (2 * a * S + b * X) ^ 2 - (b ^ 2 + 4 * a ^ 2 * D) * X ^ 2 =
      4 * a * (a * (S ^ 2 - D * X ^ 2) + b * S * X) by ring]
  exact (mul_right_inj' (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) ha)).symm

def H (a b c K P Q : ℤ) := 2 * a * K + c * Q - b * P

def I (a c D K U V P Q : ℤ) :=
  a * K ^ 2 + c * K * Q + a * D * (P ^ 2 - Q ^ 2) + U * P - V * Q

def Z (b D K J L U P Q : ℤ) :=
  b * (K ^ 2 + D * (P ^ 2 - Q ^ 2)) + 2 * U * K - K * (3 * L + 5 * J ^ 2) * Q

/-- 这条等式对任意 P、Q 都成立，故因子 a 在求值以前就能提出。 -/
theorem common_factor (he : b * c * K - b * V + c * U = -(a * K * (3 * L + 5 * J ^ 2)))
    (P Q : ℤ) :
    b * I a c D K U V P Q + U * H a b c K P Q = a * Z b D K J L U P Q := by
  unfold I H Z
  linear_combination Q * he

/-- 以平方为变量写出的八次整式，不含额外的整体因子 a。 -/
def resultant (a b c D K J L U V X Y : ℤ) :=
  let P := X ^ 2
  let Q := Y ^ 2
  let h := H a b c K P Q
  I a c D K U V P Q ^ 2 - P * h * Z b D K J L U P Q - D * P ^ 2 * h ^ 2

private theorem cancel_factor {P h i z t : ℤ}
    (ha : a ≠ 0) (hf : a * t ^ 2 + b * P * t - a * D * P ^ 2 - U * P = 0)
    (hi : i = -(h * t)) (hz : b * i + U * h = a * z) :
    i ^ 2 - P * h * z - D * P ^ 2 * h ^ 2 = 0 := by
  apply mul_left_cancel₀ ha
  rw [mul_zero,mul_sub,mul_sub,show a * (P * h * z) = P * h * (a * z) by ring, ← hz,hi]
  linear_combination h ^ 2 * hf

/-- 不除以 H，故两式相减后线性项消失的点仍保留。 -/
theorem eliminate (ha : a ≠ 0) (hk : R * Y - S * X = K)
    (hs : a * (S ^ 2 - D * X ^ 2) + b * S * X = U)
    (hr : a * (R ^ 2 - D * Y ^ 2) + c * R * Y = V)
    (he : b * c * K - b * V + c * U = -(a * K * (3 * L + 5 * J ^ 2))) :
    resultant a b c D K J L U V X Y = 0 := by
  let P := X ^ 2
  let Q := Y ^ 2
  let t := S * X
  have hf : a * t ^ 2 + b * P * t - a * D * P ^ 2 - U * P = 0 := by
    dsimp only [t,P]
    linear_combination X ^ 2 * hs
  have hg : a * (t + K) ^ 2 + c * Q * (t + K) - a * D * Q ^ 2 - V * Q = 0 := by
    rw [show t + K = R * Y by dsimp only [t]; linear_combination -hk]
    dsimp only [Q]
    linear_combination Y ^ 2 * hr
  refine cancel_factor ha hf ?_ (common_factor (D := D) he P Q)
  unfold I H
  linear_combination hg - hf

/-- 任意整数对偶向量和中心同时给出两个 Pell 方程、精确半整数读数与八次消元式。 -/
theorem dual_pell (hC : C ≠ 0) (hn : n ≠ 0) (u v Q X Y : ℤ) :
    let D := u * Q - v ^ 2
    let K := u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2
    let J := C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)
    let R := u * Y - v * X
    let S := v * Y - Q * X
    let L := 5 * J * (R * Y + S * X) + n * (R ^ 2 + S ^ 2 - D * (X ^ 2 + Y ^ 2))
    let a := C * n
    let b := 5 * C * J + 3 * n * K
    let c := 5 * C * J - 3 * n * K
    ∃ U V : ℤ, 2 * U = C * L - n * K * J - b * K ∧
      2 * V = C * L + n * K * J + c * K ∧ R * Y - S * X = K ∧
      (2 * a * S + b * X) ^ 2 - (b ^ 2 + 4 * a ^ 2 * D) * X ^ 2 = 4 * a * U ∧
      (2 * a * R + c * Y) ^ 2 - (c ^ 2 + 4 * a ^ 2 * D) * Y ^ 2 = 4 * a * V ∧
      resultant a b c D K J L U V X Y = 0 := by
  intro D K J R S L a b c
  obtain ⟨hk,hj⟩ := dual_identity C u v Q X Y
  obtain ⟨U,V,hu,hv,hs,hr,he⟩ := split (n := n) (L := L) hk hj rfl
  have ha : a ≠ 0 := mul_ne_zero hC hn
  exact ⟨U,V,hu,hv,hk,(pell_iff ha).mp hs,(pell_iff ha).mp hr,eliminate ha hk hs hr he⟩

end Erdos677.DualPell
