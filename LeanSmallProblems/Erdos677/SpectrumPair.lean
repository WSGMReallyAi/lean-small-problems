module

public import LeanSmallProblems.Erdos677.SpectrumBlock

/-!
# 镜像配对的单个乘积整除式

若 y=x+t 且 t∣C，则 x、y 同时整除 C 等价于 xy∣tC。
其逆向相当于从 C/x 和 C/y 的整数差与整数积恢复两个整数。
-/

@[expose] public section
namespace Erdos677.SpectrumPair

variable {x y t C r : ℕ}

theorem cancel (hx : 0 < x) (h : x * x.gcd C ∣ C ^ 2) : x ∣ C := by
  let g := x.gcd C
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have h₁ : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g * (C / g) = C := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h₃ : x / g ∣ (C / g)^2 := by
    rw [← Nat.mul_dvd_mul_iff_left (pow_pos hg 2),← mul_pow,h₂,
      show g^2 * (x / g) = x * g by rw [sq,mul_assoc,h₁,mul_comm]]
    exact h
  have h₄ : x / g = 1 := ((Nat.coprime_div_gcd_div_gcd hg).pow_right 2).eq_one_of_dvd h₃
  rw [h₄,mul_one] at h₁
  exact h₁ ▸ (show g ∣ C from Nat.gcd_dvd_right _ _)

theorem together (hx : 0 < x) (he : y = x + t) (hd : t ∣ C) :
    x ∣ C ∧ y ∣ C ↔ x*y ∣ t*C := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
    rw [show y - x = t by omega] at h₃
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul h₃ (Nat.lcm_dvd h₁ h₂)
  · rintro ⟨w,hw⟩
    obtain ⟨r,hr⟩ := hd
    have h₀ : C ^ 2 = x * y * w * r := by
      rw [← hw,mul_comm t,mul_assoc,← hr,sq]
    have eq : y*r = x*r + C := by rw [he,add_mul,← hr]
    constructor
    · apply cancel hx
      have hh : x.gcd C ∣ y*r := by
        rw [eq]
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
      rw [h₀,show x*y*w*r = x*(y*r)*w by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left x hh) _
    · apply cancel (by omega)
      have hh : y.gcd C ∣ x*r := by
        have hv : y.gcd C ∣ y*r := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
        rw [eq] at hv
        exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp hv
      rw [h₀,show x*y*w*r = y*(x*r)*w by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left y hh) _

theorem square (hx : 0 < x) (he : y = x + t) (hd : t ∣ C) :
    x ∣ C ∧ y ∣ C ↔ (x+y)^2 - t^2 ∣ 4*t*C := by
  have h₀ : (x+y)^2 = 4*(x*y) + t^2 := by rw [he]; ring
  rw [together hx he hd,h₀,Nat.add_sub_cancel,mul_assoc 4 t C,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)]

end Erdos677.SpectrumPair
