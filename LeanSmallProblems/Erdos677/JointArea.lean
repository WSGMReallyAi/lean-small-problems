module

public import LeanSmallProblems.Erdos677.JointLinear

/-!
# 同一曲线上三个候选点的面积

在共同的格子处，坐标模 q 消失且切线型模 q² 消失。
对三点的三对公共模数计重。同一素数出现三次时也可合并。
-/

@[expose] public section
namespace Erdos677.JointArea
variable {A B q r x y u v w t : ℤ}

structure Contact (A B q x y : ℤ) : Prop where
  first : q ∣ x
  second : q ∣ y
  tangent : q ^ 2 ∣ A * x - B * y

theorem Contact.reduce (h : Contact A B q x y) (hr : r ∣ q) :
    Contact A B r x y :=
  ⟨hr.trans h.first, hr.trans h.second, (pow_dvd_pow_of_dvd hr 2).trans h.tangent⟩

theorem Contact.sub (h : Contact A B q x y) (g : Contact A B q u v) :
    Contact A B q (x - u) (y - v) := by
  refine ⟨dvd_sub h.first g.first, dvd_sub h.second g.second, ?_⟩
  rw [show A * (x - u) - B * (y - v) = (A * x - B * y) - (A * u - B * v) by ring]
  exact dvd_sub h.tangent g.tangent

theorem wedge (h : Contact A B q x y) (g : Contact A B r u v)
    (hr : r ∣ q) (ha : IsCoprime (q * r ^ 2) A) : q * r ^ 2 ∣ x * v - u * y := by
  apply ha.dvd_of_dvd_mul_left
  rw [show A * (x * v - u * y) = (A * x - B * y) * v - y * (A * u - B * v) by ring]
  apply dvd_sub
  · have hh : q * r ^ 2 ∣ q ^ 2 * r := by
      obtain ⟨d, hd⟩ := hr
      exact ⟨d, by rw [hd]; ring⟩
    exact hh.trans (mul_dvd_mul h.tangent g.second)
  · exact mul_dvd_mul h.second g.tangent

def area (x y u v w t : ℤ) := (u - x) * (t - y) - (w - x) * (v - y)

theorem single (hx : q ∣ u - x) (hy : q ∣ v - y) (w t : ℤ) :
    q ∣ area x y u v w t :=
  dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

theorem triple (h : Contact A B q x y) (g : Contact A B q u v)
    (l : Contact A B r w t) (hr : r ∣ q) (ha : IsCoprime (q * r ^ 2) A) :
    q * r ^ 2 ∣ area x y u v w t :=
  wedge (g.sub h) (l.sub (h.reduce hr)) hr ha

theorem translate (x y u v w t i j : ℤ) :
    area (x + i) (y + j) (u + i) (v + j) (w + i) (t + j) = area x y u v w t := by
  simp [area]

/-- 对 f + C / X 取凸性不等式，得到三段间距乘积的精确分母。 -/
theorem compare {X Y Z a b c C : ℝ} (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (h : (b + C / Y - (a + C / X)) * (Z - X) ≤
      (c + C / Z - (a + C / X)) * (Y - X)) :
    (b - a) * (Z - X) - (c - a) * (Y - X) ≤
      C * (Y - X) * (Z - X) * (Z - Y) / (X * Y * Z) := by
  have he : C * (Y - X) * (Z - X) * (Z - Y) / (X * Y * Z) =
      (C / Z - C / X) * (Y - X) - (C / Y - C / X) * (Z - X) := by
    field_simp
    ring
  rw [he]
  linarith

end Erdos677.JointArea
