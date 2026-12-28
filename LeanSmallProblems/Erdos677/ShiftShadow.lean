module

public import LeanSmallProblems.Erdos677.ExactPeriod

/-!
# 固定间距下反射起点的全部同余

若 n + a + k + 1 是足够大模数的倍数，则 n 段模给定精度
等同于 a 段倒序取反。周期损耗保持不变，最小公倍数获得符号 (-1) ^ k。
右段的起点模同一模数等于 b，两个正区间可以重叠。
-/

@[expose] public section
namespace Erdos677.ShiftShadow
open Finset Period

variable {n m a b k q d : ℕ}

theorem translate (h : n ≡ a [MOD q]) (k : ℕ) : prodI n k ≡ prodI a k [MOD q] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [prodI,prodI]
    exact ((h.add_right k).add_right 1).mul ih

theorem reflect (h : q ∣ n + a + k + 1) :
    (prodI n k : ℤ) ≡ (-1) ^ k * prodI a k [ZMOD q] := by
  rw [← prod_Ioc_eq_prodI,← prod_Ioc_eq_prodI,prod_Ioc_eq_prod_range,
    prod_Ioc_eq_prod_range,Nat.cast_prod,Nat.cast_prod,
    ← prod_range_reflect (fun i => ((a + 1 + i : ℕ) : ℤ)) k,
    show (-1 : ℤ) ^ k = ∏ _i ∈ range k, (-1 : ℤ) by simp,← prod_mul_distrib]
  apply Int.ModEq.prod
  intro i hi
  have ht : i ≤ k - 1 := by have := mem_range.mp hi; omega
  have hk : 1 ≤ k := by have := mem_range.mp hi; omega
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  convert Int.natCast_dvd_natCast.mpr h using 1
  simp only [Nat.cast_add,Nat.cast_sub ht,Nat.cast_sub hk]
  push_cast
  ring

def precision (a b k q : ℕ) := Nat.lcmUpto k * (loss a k * (loss b k * q))

theorem pos (a b k : ℕ) (hq : 0 < q) : 0 < precision a b k q :=
  Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.mul_pos (loss_pos _ _) (Nat.mul_pos (loss_pos _ _) hq))

theorem reads (hk : 0 < k) (hd : d = a + b + k + 1) (hn : a < n)
    (ht : precision a b k q ∣ n + a + k + 1) :
    loss n k = loss a k ∧ loss (n + d) k = loss b k ∧
    ((lcmInterval n k : ℕ) : ℤ) ≡ (-1) ^ k * lcmInterval a k [ZMOD q] ∧
    lcmInterval (n + d) k ≡ lcmInterval b k [MOD q] := by
  let T := n + a + k + 1
  have hL : Nat.lcmUpto k ∣ T := (dvd_mul_right _ _).trans ht
  have h₀ : loss n k = loss a k := by
    have hm := mixed_loss (a := a) hk (by omega : 0 < n - a)
      (hL.trans ((dvd_of_eq (show T = a + (n - a) + a + k + 1 by unfold T; omega)).trans
        ((dvd_lcm_right _ _).trans (dvd_lcm_right _ _))))
    rwa [Nat.add_sub_of_le hn.le] at hm
  have h₁ : loss (n + d) k = loss b k := by
    rw [show n + d = b + T by unfold T; omega]
    exact mixed_loss hk (by unfold T; omega)
      (hL.trans ((dvd_lcm_left _ _).trans (dvd_lcm_right _ _)))
  have hp : loss a k * (loss b k * q) ∣ T := (dvd_mul_left _ _).trans ht
  refine ⟨h₀,h₁,?_,?_⟩
  · have hu := reflect (n := n) (a := a) (k := k)
      ((Nat.mul_dvd_mul_left _ (dvd_mul_left q (loss b k))).trans hp)
    rw [← recover,← recover,h₀,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      mul_left_comm ((-1 : ℤ) ^ k)] at hu
    exact Int.ModEq.mul_left_cancel' (c := (loss a k : ℤ)) (by exact_mod_cast (loss_pos a k).ne') hu
  · have hu : n + d ≡ b [MOD loss b k * q] := by
      rw [show n + d = b + T by unfold T; omega]
      simpa using ((Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left _ _).trans hp)).add_left b)
    have hv := translate hu k
    rw [← recover,← recover,h₁] at hv
    exact Nat.ModEq.mul_left_cancel' (loss_pos b k).ne' hv

theorem choose (a b k H : ℕ) (hq : 0 < q) :
    ∃ n, H ≤ n ∧ a < n ∧ precision a b k q ∣ n + a + k + 1 := by
  let u := H + a + a + k + 2
  let t := precision a b k q * u
  have hu : u ≤ t := Nat.le_mul_of_pos_left _ (pos _ _ _ hq)
  unfold u at hu
  exact ⟨t - (a + k + 1),by omega,by omega,by
    rw [show t - (a + k + 1) + a + k + 1 = t by omega]; exact dvd_mul_right _ _⟩

end Erdos677.ShiftShadow
