module

public import LeanSmallProblems.Erdos677.RayRecover

/-!
# 本原多项式保留线性尾项

模 S 的最高指定系数为单位，故多项式的每个整常数因子也在模 S 下可逆。
这让我们可以先在任意成比例的整系数多项式上验证尾项，再转回本原部分。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial

variable {F Q : ℤ[X]} {S : ℕ} {R a b : ℤ}

/-- 直接取 X^(h+1) 的系数，不要求它是整数多项式的最高次项。 -/
theorem linearTail_of_C_mul (ht : linearTail (C b * F) S R) :
    linearTail F S R := by
  obtain ⟨u,h,H,hu,he⟩ := ht
  have hc : IsCoprime (S : ℤ) u := by
    rwa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  have hb : IsCoprime (S : ℤ) b := by
    have hh := congrArg (fun P : ℤ[X] ↦ P.coeff (h + 1)) he
    have hh' : b * F.coeff (h + 1) = u + S * H.coeff (h + 1) := by
      simpa [mul_sub, coeff_X_pow] using hh
    have hv := hc.add_mul_left_right (H.coeff (h + 1))
    rw [← hh'] at hv
    exact hv.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  obtain ⟨z,v,hv⟩ := hb
  have hi : IsCoprime (S : ℤ) v := ⟨z,b,by rw [mul_comm b]; exact hv⟩
  refine ⟨v * u,h,C z * F + C v * H,?_,?_⟩
  · simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp (hi.mul_right hc)
  · have h₁ := congrArg (C : ℤ →+* ℤ[X]) hv
    rw [map_add, map_mul, map_mul, map_one] at h₁
    calc
      F = (C z * C (S : ℤ) + C v * C b) * F := by rw [h₁, one_mul]
      _ = _ := by rw [add_mul, mul_assoc (C v), he, map_mul]; ring

/-- 通过内容的整除关系比较两种规范化，不要求 a、b 互素。证明只需 b 非零。 -/
theorem linearTail_of_proportional (hb : b ≠ 0) (he : C a * F = C b * Q)
    (ht : linearTail Q S R) : linearTail F.primPart S R := by
  have hd : b ∣ a * F.content := by
    apply dvd_trans _ (associated_content_C_mul a F).dvd
    rw [dvd_content_iff_C_dvd, he]
    exact dvd_mul_right _ _
  obtain ⟨c,hc⟩ := hd
  have hq : C c * F.primPart = Q := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hb)
    rw [← mul_assoc, ← map_mul, ← hc, map_mul, mul_assoc, ← eq_C_content_mul_primPart, he]
  apply linearTail_of_C_mul (b := c)
  rwa [hq]

end Erdos677.Ray
