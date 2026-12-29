module

public import LeanSmallProblems.Erdos677.PoleUniform

/-!
# 无理极限的取等界，以及严格分支的统一幂差

输入为极点、无穷远消失阶与导数计算给出的两个数值不等式。
-/

@[expose] public section
namespace Erdos677.PoleLimit
open Finset Packets PolePrice PoleUniform
noncomputable section

variable {k d b s : ℕ}

def slack (k : ℕ) := 2 * k * (k - 1)
def factor (k : ℕ) := 4 * (k - 1) + 1
def power (k : ℕ) := 2 * k * factor k + 1

theorem boundary (hd : 2 ≤ d) (hp : k * s ≤ b + slack k)
    (he : k * s = d * b) :
    (d-1)*b ≤ slack k ∧ b ≤ slack k ∧ k * s ≤ 2 * slack k := by
  have h := Nat.mul_le_mul_right b hd
  rw [Nat.sub_mul,one_mul]
  omega

theorem compare (hk : 0 < k) (hd : 2 ≤ d) (hp : k * s ≤ b + slack k)
    (he : k * s < d * b) : (power k + 1) * s ≤ 2 * factor k * (d * b) := by
  let n := d * b-k * s
  have en : d * b = k * s+n := (Nat.add_sub_of_le he.le).symm
  have hn : 1 ≤ n := Nat.sub_pos_of_lt he
  have ht := Nat.mul_le_mul_right b hd
  have hs : k * s ≤ 2 * slack k + n := by omega
  have hc : s ≤ factor k * n := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k * s ≤ 2 * slack k + n := hs
      _ ≤ (2 * slack k) * n + k*n :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hn) (Nat.le_mul_of_pos_left n hk)
      _ = k * (factor k * n) := by unfold factor slack; ring
  rw [en]
  unfold power
  nlinarith only [hc]

/-- 取高度时不需要预先给出 d、s、格权、极点位置或函数个数。
    本定理只比较格权乘积，不把它等同于约分后的实际分母。 -/
theorem uniform (hk : 0 < k) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ (δ : ℕ × ℕ → ℕ) (d s : ℕ), 2 ≤ d → 0 < s →
        k * s ≤ (∑ z ∈ grid k, δ z) + slack k →
        k * s < d * ∑ z ∈ grid k, δ z →
        m ^ ((power k + 1) * s) < (weight m n k δ ^ d) ^ power k := by
  have hb : k * (2 * factor k) < power k := by
    unfold power
    rw [← mul_assoc,mul_comm k 2]
    omega
  obtain ⟨H,hH⟩ := all_lower hk hb
  refine ⟨H,fun m n hm he hh δ d s hd hs hp hlt => ?_⟩
  let w := fun z => δ z * d
  have hw : (∑ z ∈ grid k, w z) = d * ∑ z ∈ grid k, δ z := by
    simp only [w,← sum_mul,mul_comm d]
  have ht : 0 < ∑ z ∈ grid k, w z := by rw [hw]; omega
  have hl := multiply (fun _ _ => pow_pos (by omega : 0 < m) (2 * factor k)) (hH m n hm he hh) ht
  rw [prod_pow_eq_pow_sum,← pow_mul,hw] at hl
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < m)
    (compare hk hd hp hlt)) ?_
  have hz : ∀ z, (packet m n k z ^ power k) ^ w z =
      ((packet m n k z ^ δ z) ^ d) ^ power k := by
    intro z
    rw [← pow_mul,← pow_mul,← pow_mul, mul_comm (power k)]
    simp [w,mul_assoc]
  simp_rw [hz] at hl
  rw [prod_pow,prod_pow] at hl
  exact hl

end
end Erdos677.PoleLimit
