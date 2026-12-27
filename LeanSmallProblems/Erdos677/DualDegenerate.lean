module

public import LeanSmallProblems.Erdos677.DualPell

/-!
# 对偶行列式为零时的单点排除

从原始叉积坐标读出两个二次型之差。行列式为零时，若两个线性因子
相等，二次型之差就是共同因子乘以 R − S。严格大小界再迫使该因子为零。
-/

@[expose] public section
namespace Erdos677.DualDegenerate

/-- 任意叉积和中心给出的两个二次型之差，无须行列式或 K 非零。 -/
theorem difference (C n u v Q X Y : ℤ) :
    let D := u * Q - v ^ 2
    let K := u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2
    let J := C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)
    let R := u * Y - v * X
    let S := v * Y - Q * X
    let a := C * n
    let b := 5 * C * J + 3 * n * K
    let c := 5 * C * J - 3 * n * K
    let U := a * (S ^ 2 - D * X ^ 2) + b * S * X
    let V := a * (R ^ 2 - D * Y ^ 2) + c * R * Y
    V - U = (n + 5 * C) * K * J := by
  obtain ⟨hk,hj⟩ := DualPell.dual_identity C u v Q X Y
  dsimp only
  linear_combination n * hj + 5 * C * (C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)) * hk

/-- 两条线性读数相等时的整数排除。K 的正性由原始坐标推出。 -/
theorem exclude_zero {C n u v Q X Y : ℤ} (hC : 0 < C) (hn : 0 < n)
    (hQ : 0 < Q) (hX : 0 < X) (hS : 0 < v * Y - Q * X) :
    let D := u * Q - v ^ 2
    let K := u * Y ^ 2 - 2 * v * X * Y + Q * X ^ 2
    let J := C * (u - Q) - 3 * (u * Y ^ 2 - Q * X ^ 2)
    let R := u * Y - v * X
    let S := v * Y - Q * X
    let I₁ := C * n * S + (5 * C * J + 3 * n * K) * X
    let I₂ := C * n * R + (5 * C * J - 3 * n * K) * Y
    I₁ = I₂ → |(n + 5 * C) * K * J| < |R - S| → D ≠ 0 := by
  intro D K J R S I₁ I₂ he hsmall hD
  change 0 < S at hS
  have hs : S ^ 2 + D * Y ^ 2 = Q * K := by
    dsimp only [S,D,K]
    ring
  rw [hD,zero_mul,add_zero] at hs
  have hK : 0 < K := pos_of_mul_pos_right (hs ▸ sq_pos_of_pos hS) hQ.le
  have hp : (R - S) * I₁ = (n + 5 * C) * K * J := by
    have hd := difference C n u v Q X Y
    change C * n * (R ^ 2 - D * Y ^ 2) + (5 * C * J - 3 * n * K) * R * Y -
      (C * n * (S ^ 2 - D * X ^ 2) + (5 * C * J + 3 * n * K) * S * X) =
      (n + 5 * C) * K * J at hd
    rw [hD] at hd
    dsimp only [I₁,I₂] at he ⊢
    linear_combination hd + R * he
  have hi : I₁ = 0 := by
    by_contra hne
    rw [← hp,abs_mul] at hsmall
    have hm : 1 ≤ |I₁| := abs_pos.mpr hne
    exact not_lt_of_ge (le_mul_of_one_le_right (abs_nonneg _) hm) hsmall
  rw [hi,mul_zero] at hp
  have hj := (mul_eq_zero.mp hp.symm).resolve_left (by positivity)
  dsimp only [I₁] at hi
  rw [hj,mul_zero,zero_add] at hi
  exact (show 0 < C * n * S + 3 * n * K * X by positivity).ne' hi

end Erdos677.DualDegenerate
