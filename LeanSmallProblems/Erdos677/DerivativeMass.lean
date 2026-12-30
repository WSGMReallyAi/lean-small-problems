module

public import LeanSmallProblems.Erdos677

/-!
# 真实余因子之和、双侧乘积与整段缩放

对导数的保留部分只假设逐侧的因子界。上下界均为自然数不等式，
不依赖两个区间的最小公倍数相等或给定起点次序。
-/

@[expose] public section
namespace Erdos677.DerivativeMass
open Finset

/-- 每项取真实最小公倍数除以该项所得的整数，再求和。 -/
def R (x k : ℕ) : ℕ :=
  ∑ i ∈ Ioc x (x + k), lcmInterval x k / i

theorem weighted (x k : ℕ) :
    ∑ i ∈ Ioc x (x + k), i * (lcmInterval x k / i) = k * lcmInterval x k := by
  calc
    _ = ∑ _i ∈ Ioc x (x + k), lcmInterval x k := by
      refine sum_congr rfl fun i hi => ?_
      exact Nat.mul_div_cancel' (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
    _ = _ := by simp

theorem lower (x k : ℕ) :
    k * lcmInterval x k ≤ (x + k) * R x k := by
  rw [← weighted, R, mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (mem_Ioc.mp hi).2

theorem upper (x k : ℕ) :
    (x + 1) * R x k ≤ k * lcmInterval x k := by
  rw [← weighted, R, mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (mem_Ioc.mp hi).1

variable {x y k u v s t c : ℕ}

theorem retained (hk : 0 < k) (hu : R x k ≤ k * (x + k) ^ s * u) :
    lcmInterval x k ≤ (x + k) ^ (s + 1) * u := by
  apply Nat.le_of_mul_le_mul_left _ hk
  calc
    _ ≤ (x + k) * (k * (x + k) ^ s * u) := (lower x k).trans (Nat.mul_le_mul_left _ hu)
    _ = _ := by ring

theorem lower_pair (hk : 0 < k) (hu : R x k ≤ k * (x + k) ^ s * u)
    (hv : R y k ≤ k * (y + k) ^ t * v) :
    lcmInterval x k * lcmInterval y k ≤
      (x + k) ^ (s + 1) * (y + k) ^ (t + 1) * u * v := by
  calc
    _ ≤ ((x + k) ^ (s + 1) * u) * ((y + k) ^ (t + 1) * v) :=
      Nat.mul_le_mul (retained hk hu) (retained hk hv)
    _ = _ := by ring

theorem upper_pair (hu : u ≤ R x k) (hv : v ≤ R y k) :
    (x + 1) * (y + 1) * u * v ≤ k ^ 2 * lcmInterval x k * lcmInterval y k := by
  calc
    _ = ((x + 1) * u) * ((y + 1) * v) := by ring
    _ ≤ (k * lcmInterval x k) * (k * lcmInterval y k) :=
      Nat.mul_le_mul ((Nat.mul_le_mul_left _ hu).trans (upper x k))
        ((Nat.mul_le_mul_left _ hv).trans (upper y k))
    _ = _ := by ring

/-- 长度为正时，把整段逐项乘以 c，其最小公倍数也乘以 c。 -/
theorem scale_lcm (x c : ℕ) (hk : 0 < k) :
    (Ioc x (x + k)).lcm (fun i => c * i) = c * lcmInterval x k := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun i hi => Nat.mul_dvd_mul_left _
      (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
  have cd : c ∣ (Ioc x (x + k)).lcm (fun i => c * i) :=
    (dvd_mul_right c (x + 1)).trans
      (dvd_lcm (f := fun i => c * i) (mem_Ioc.mpr ⟨by omega, by omega⟩))
  rw [← Nat.dvd_div_iff_mul_dvd cd]
  apply Finset.lcm_dvd
  intro i hi
  rw [Nat.dvd_div_iff_mul_dvd cd]
  exact dvd_lcm (f := fun i => c * i) hi

theorem scale (x : ℕ) (hk : 0 < k) (hc : 0 < c) :
    ∑ i ∈ Ioc x (x + k), ((Ioc x (x + k)).lcm (fun j => c * j)) / (c * i) =
      R x k := by
  rw [scale_lcm x c hk, R]
  exact sum_congr rfl fun _ _ => Nat.mul_div_mul_left _ _ hc

end Erdos677.DerivativeMass
