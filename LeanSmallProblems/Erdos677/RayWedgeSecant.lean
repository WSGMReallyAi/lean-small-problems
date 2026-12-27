module

public import LeanSmallProblems.Erdos677.RayWedge
public import LeanSmallProblems.Erdos677.RaySecant

/-!
# 比例行列式、原始多项式内容和本原多项式差商

原始比例在一点取到目标值时，经两端的内容修正，行列式与本原差商
只差自变量距离。这同时给出有序比较和有限模数检验的接口。
-/

@[expose] public section
namespace Erdos677.Ray
open Polynomial Finset

/-- 系数、函数值向量和原始多项式的三个公因数分别保留。 -/
theorem wedge_secant {A B P : ℤ[X]} {u v c x : ℤ}
    (h : ∀ z, u * A.eval z + v * B.eval z = c * P.eval z) (hx : P.eval x = 0) (y : ℤ) :
    ∃ w : ℤ, P.eval y = (y - x) * w ∧ y - x ∣ w - P.derivative.eval x ∧
      Int.gcd u v * (A.eval x * B.eval y - B.eval x * A.eval y).natAbs =
        Int.gcd (A.eval x) (B.eval x) * c.natAbs * (y - x).natAbs * w.natAbs ∧
      ∀ M : ℕ, 0 < M → ((M : ℤ) ∣ P.eval y ↔
        (↑(M / M.gcd w.natAbs : ℕ) : ℤ) ∣ y - x) := by
  obtain ⟨w,he,hd,hm⟩ := secant_spec P x y
  rw [hx, sub_zero] at he hm
  refine ⟨w,he,hd,?_,hm⟩
  have h₀ := h x
  rw [hx,mul_zero] at h₀
  rw [wedge_root_exact h₀, h, he, Int.natAbs_mul, Int.natAbs_mul, mul_assoc, mul_assoc]

/-- 正反中心乘积给出上述定理中的两列，缩放常数恰为原始多项式内容。 -/
theorem scaled_wedge_data (k A B p q G : ℕ) (z : ℤ) :
    let L := ∏ i ∈ Ioc 0 (k / 2), scaledPair k G p i
    let T := ∏ i ∈ Ioc 0 (k / 2), scaledPair k G q i
    (-(↑(A * p ^ (k % 2) : ℕ) : ℤ)) * L.eval z +
      (↑(B * q ^ (k % 2) : ℕ) : ℤ) * T.eval z =
        (scaledRaw k A B p q G).content * (scaledPoly k A B p q G).eval z := by
  have h := congrArg (eval z) (scaledRaw k A B p q G).eq_C_content_mul_primPart
  rw [eval_mul,eval_C] at h
  intro L T
  rw [scaledPoly, ← h, scaledRaw, eval_sub, eval_mul, eval_mul, eval_C, eval_C]
  unfold L T
  ring

/-- 把所有模数的有限精度压到一个有效模数。不要求差商为单位。 -/
theorem secant_joint {ι : Type*} (I : Finset ι) (F : ι → ℤ[X]) (M : ι → ℕ)
    (hm : ∀ i ∈ I, 0 < M i) (x y : ℤ) :
    ∃ w : ι → ℤ, (∀ i, (F i).eval y - (F i).eval x = (y - x) * w i ∧
      y - x ∣ w i - (F i).derivative.eval x) ∧
      ((∀ i ∈ I, (M i : ℤ) ∣ (F i).eval y - (F i).eval x) ↔
        (I.lcm fun i ↦ M i / (M i).gcd (w i).natAbs) ∣ (y - x).natAbs) := by
  choose w hw hd he using fun i ↦ secant_spec (F i) x y
  refine ⟨w,fun i ↦ ⟨hw i,hd i⟩,?_,?_⟩
  · exact fun h ↦ Finset.lcm_dvd fun i hi ↦
      Int.natCast_dvd.mp ((he i _ (hm i hi)).mp (h i hi))
  · intro h i hi
    exact (he i _ (hm i hi)).mpr (Int.natCast_dvd.mpr ((dvd_lcm hi).trans h))

end Erdos677.Ray
