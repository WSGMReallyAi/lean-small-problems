module

public import Mathlib

/-!
# 同一整数的两份乘积表示与任意子模数上的行列式
-/

@[expose] public section
namespace Erdos677.TransferResidue

variable {q c e R S m g a b u v : ℤ}

/-- 只需对消去的两个因子要求互素。
    两份表示只要求模 q 相同，不要求在整数中相等。 -/
theorem transfer_iff (hg : g ∣ q) (he : IsCoprime q e) (hR : IsCoprime q R)
    (hcR : q ∣ c * R - m) (heS : q ∣ e * S - m) :
    g ∣ a * R - b * S ↔ g ∣ a * e - b * c := by
  have hd : g ∣ c * R - e * S := by
    rw [show c * R - e * S = (c * R - m) - (e * S - m) by ring]
    exact hg.trans (dvd_sub hcR heS)
  constructor
  · intro h
    apply (hR.of_isCoprime_of_dvd_left hg).dvd_of_dvd_mul_left
    rw [show R * (a * e - b * c) = e * (a * R - b * S) - b * (c * R - e * S) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h e) (dvd_mul_of_dvd_right hd b)
  · intro h
    apply (he.of_isCoprime_of_dvd_left hg).dvd_of_dvd_mul_left
    rw [show e * (a * R - b * S) = R * (a * e - b * c) + b * (c * R - e * S) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h R) (dvd_mul_of_dvd_right hd b)

/-- 同一子模数的两份线性关系必使系数行列式被该模数整除。 -/
theorem determinant (hg : g ∣ q) (hR : IsCoprime q R)
    (ha : g ∣ a * R - b * S) (hu : g ∣ u * R - v * S) :
    g ∣ a * v - b * u := by
  apply (hR.of_isCoprime_of_dvd_left hg).dvd_of_dvd_mul_left
  rw [show R * (a * v - b * u) = v * (a * R - b * S) - b * (u * R - v * S) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right ha v) (dvd_mul_of_dvd_right hu b)

end Erdos677.TransferResidue
