module

public import LeanSmallProblems.Erdos677.ReadJoint

/-!
# 二值割和整系数标记。非平凡割与等势有向割的最少格数
-/

@[expose] public section
namespace Erdos677.ReadCuts
open Finset ReadBase ReadJoint

variable {n t m s k a b : ℕ}

lemma diff (n t m s : ℕ) (u v : ℕ → ℤ) :
    joint n t m s (fun i j => u i - v j) = ReadBase.read n t u - ReadBase.read m s v := by
  unfold joint ReadBase.read
  simp only [mul_sub,sum_sub_distrib,← sum_mul,ReadBase.unit,one_mul]

theorem agreement (ht : n < t) (hs : m < s) (u v : ℕ → ℤ)
    (hu : ∀ i ≤ n, u i = 0 ∨ u i = 1) (hv : ∀ j ≤ m, v j = 0 ∨ v j = 1) :
    (ReadBase.read n t u - ReadBase.read m s v).natAbs.gcd (common n t m s) =
      (range (n+1)).lcm fun i => (range (m+1)).lcm fun j =>
        if u i = v j then cell n t m s i j else 1 := by
  rw [← diff,measure ht hs]
  refine Finset.lcm_congr rfl fun i hi => Finset.lcm_congr rfl fun j hj => ?_
  rcases hu i (Nat.le_of_lt_succ (mem_range.mp hi)) with h|h <;>
    rcases hv j (Nat.le_of_lt_succ (mem_range.mp hj)) with e|e <;> simp [h,e]

lemma crossing (ha : a ≤ k) (hb : b ≤ k) (hl : 2 ≤ a + b) (hu : a + b + 2 ≤ 2 * k) :
    2 * (k - 1) ≤ a * (k - b) + b * (k - a) := by
  have hk : 1 ≤ k := by omega
  zify [hk,ha,hb] at *
  nlinarith [mul_nonneg (show 0 ≤ (a : ℤ) + b - 2 by omega)
    (show 0 ≤ 2 * (k : ℤ) - a - b - 2 by omega),sq_nonneg ((a : ℤ) - b)]

lemma direction (ha : 1 ≤ a) (hh : a < k) : k - 1 ≤ a * (k - a) := by
  have := crossing hh.le hh.le (by omega) (by omega)
  omega

def tilt (k i j : ℕ) : ℤ :=
  2 - (if i = j then (k : ℤ) else 0) - (if i + j = k+1 then (k : ℤ) else 0)

lemma row (hl : 1 ≤ a) (hh : a ≤ k) : ∑ j ∈ Icc 1 k, tilt k a j = 0 := by
  have hm : a ∈ Icc 1 k := mem_Icc.mpr ⟨hl,hh⟩
  have hr : k+1-a ∈ Icc 1 k := mem_Icc.mpr ⟨by omega,by omega⟩
  have he (j : ℕ) : a+j = k+1 ↔ k+1-a = j := by omega
  simp only [tilt,sum_sub_distrib,he,sum_const,sum_ite_eq,ite_eq_left hm,ite_eq_left hr,
    Nat.card_Icc]
  simp
  ring

lemma col (hl : 1 ≤ a) (hh : a ≤ k) : ∑ j ∈ Icc 1 k, tilt k j a = 0 := by
  rw [← row hl hh]
  exact sum_congr rfl fun j _ => by simp [tilt,eq_comm,add_comm]

end Erdos677.ReadCuts
