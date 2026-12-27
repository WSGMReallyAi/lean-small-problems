module

public import LeanSmallProblems.Erdos677.RayMixedBand

/-!
# 两条整行的判别式与对偶向量
-/

@[expose] public section
namespace Erdos677.Ray

/-- 消元的判别式由原来的两条行的叉积直接给出。 -/
theorem row_discriminant {α : Type*} [CommRing α] (a b c d e f x y : α) :
    let N := mixedForm a b c x y
    let K := mixedForm d e f x y
    (K * b - N * e) ^ 2 - 4 * (K * a - N * d) * (K * c - N * f) =
      ((b * f - c * e) * y ^ 2 - 2 * (c * d - a * f) * x * y +
        (a * e - b * d) * x ^ 2) ^ 2 := by
  dsimp [mixedForm]
  ring

theorem row_dual_square {α : Type*} [CommRing α] (u v Q x y : α) :
    Q * (u * y ^ 2 - 2 * v * x * y + Q * x ^ 2) - (u * Q - v ^ 2) * y ^ 2 =
      (Q * x - v * y) ^ 2 := by ring

theorem row_dual_scale {u v Q x y g : ℤ} (hx : g ∣ x) (hy : g ∣ y) :
    g ^ 2 ∣ u * y ^ 2 - 2 * v * x * y + Q * x ^ 2 := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨u * q ^ 2 - 2 * v * p * q + Q * p ^ 2, by ring⟩

theorem row_polar_error (Q ξ A B θ η δ y : ℝ) :
    let u := Q * ξ ^ 2 + A * θ + η
    let v := Q * ξ + B * θ
    let x := (ξ - δ) * y
    u * y ^ 2 - 2 * v * x * y + Q * x ^ 2 =
      ((A - 2 * ξ * B) * θ + η + 2 * δ * B * θ + Q * δ ^ 2) * y ^ 2 := by
  dsimp
  ring

/-- 对偶三整数在主部上的联合消元，已乘去分母。 -/
theorem row_dual_trace (l t M C n m Z J : ℝ)
    (hm : C ^ 2 * (Z - 2) = 36 * M ^ 2)
    (hj : m ^ 2 * J ^ 2 * (Z - 2) =
      9 * n ^ 2 * (Z + 2) * (l - t * M ^ 2) ^ 2) :
    9 * n ^ 2 * (Z + 2) * (9 * (l + t * M ^ 2) ^ 2 -
      C ^ 2 * (Z - 2) * (t * l)) - 9 * m ^ 2 * J ^ 2 * (Z - 2) = 0 := by
  linear_combination -9 * hj - 9 * n ^ 2 * (Z + 2) * t * l * hm

/-- 切线分支再测一次尺度。两项同时随公因数的平方缩放。 -/
theorem row_tangent_scale {n l J x y g : ℤ} (hx : g ∣ x) (hy : g ∣ y) :
    g ^ 2 ∣ 5 * J * x * y + n * l * (x ^ 2 + y ^ 2) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨5 * J * p * q + n * l * (p ^ 2 + q ^ 2), by ring⟩

theorem row_tangent_denominator {p q n l J : ℤ}
    (hc : IsCoprime (p * q) (p ^ 2 + q ^ 2))
    (he : 5 * J * p * q + n * l * (p ^ 2 + q ^ 2) = 0) :
    p * q ∣ n * l := by
  obtain ⟨a,b,h⟩ := hc
  refine ⟨a * (n * l) - 5 * b * J, ?_⟩
  linear_combination b * he - n * l * h

end Erdos677.Ray
