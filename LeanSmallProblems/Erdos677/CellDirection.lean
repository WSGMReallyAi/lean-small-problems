module

public import LeanSmallProblems.Erdos677.Forms

/-!
# 从共同因子的任意一层读取所有整数方向
-/

@[expose] public section
namespace Erdos677.CellDirection

open Lift

/-- 单个方向读数的等价式。允许有符号系数，t 可取模数的任意因子。 -/
theorem factor_iff {x y a b : ℤ} {u t : ℕ} (hc : IsCoprime x y) (ha : IsCoprime a b)
    (he : a * x ≡ b * y [ZMOD (u : ℤ)]) (ht : t ∣ u) (c d : ℤ) :
    (t : ℤ) ∣ c * x + d * y ↔ (t : ℤ) ∣ c * b + d * a := by
  rw [Int.natCast_dvd, Int.natCast_dvd]
  have h := congrArg (fun v : ℕ ↦ t ∣ v) (forms_eq hc ha he c d)
  simpa only [Nat.dvd_gcd_iff, ht, true_and, eq_iff_iff] using h

/-- 代入真实区间乘积等式。g 是完整公因数，t 从约去低层后的因子中选取。
对所有整数法向量 (c,d) 使用同一对本原系数。 -/
theorem all_directions {m n k i j A B : ℕ} (hi : i < k) (hj : j < k)
    (hA : 0 < A) (he : prodI m k * A = prodI n k * B) :
    let x := m + i + 1
    let y := n + j + 1
    let g := x.gcd y
    let u := g / g.gcd (Nat.lcmUpto k)
    let r := (first k A j).gcd (first k B i)
    let a := first k A j / (r : ℤ)
    let b := first k B i / (r : ℤ)
    ∀ t : ℕ, t ∣ u → ∀ c d : ℤ,
      (g : ℤ) * t ∣ c * x + d * y ↔ (t : ℤ) ∣ c * b + d * a := by
  let x := m + i + 1
  let y := n + j + 1
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold x; omega)
  have hx : (g : ℤ) * ↑(x / g) = x := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy : (g : ℤ) * ↑(y / g) = y := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  obtain ⟨hc, hm⟩ := primitive hi hj hA he
  intro x' y' g' u r a b t ht c d
  have hxy : c * (x' : ℤ) + d * y' = (g' : ℤ) * (c * ↑(x / g) + d * ↑(y / g)) := by
    rw [mul_add, mul_left_comm (g' : ℤ) c, mul_left_comm (g' : ℤ) d, hx, hy]
  rw [hxy, mul_dvd_mul_iff_left (show (g' : ℤ) ≠ 0 from by
    exact_mod_cast (show g' ≠ 0 from hg.ne'))]
  exact factor_iff (Nat.coprime_div_gcd_div_gcd hg).isCoprime hc hm ht c d

end Erdos677.CellDirection
