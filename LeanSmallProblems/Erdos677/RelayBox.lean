module

public import LeanSmallProblems.Erdos677.QuotientHeights
public import LeanSmallProblems.Erdos677.RelayTrap

/-!
# 仅由晚段不大于早段得到有界起点上的统一终止

没有先固定长度或间距。界故意取简以检验终止性，未运行候选搜索。
-/

@[expose] public section
namespace Erdos677.RelayBox
open Finset
open scoped Nat

variable {a b k N : ℕ}

theorem central (hk : 0 < k) : 16 ^ k ≤ 4 * k * k.centralBinom ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.centralBinom,Nat.choose]
  | succ n hn ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      _ = 16 * (n + 1) * 16 ^ n := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ 16 * (n + 1) * (4 * n * n.centralBinom ^ 2) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (2 * (2*n + 1) * n.centralBinom) ^ 2 := by
        nlinarith only [Nat.zero_le (n.centralBinom ^ 2)]
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ,Nat.succ_eq_add_one]; ring

theorem lower (hk : 0 < k) (hb : k ≤ b) :
    k * (b + k).choose k ≤ lcmInterval b k ∧
    k * 16 ^ k ≤ 4 * lcmInterval b k ^ 2 := by
  obtain ⟨t,ht,_,he⟩ := Cross.scale hk b
  have hu : k * (b + k).choose k ≤ lcmInterval b k := he ▸ Nat.le_mul_of_pos_right _ ht
  have hl : k * k.centralBinom ≤ lcmInterval b k :=
    (Nat.mul_le_mul_left k (Nat.choose_le_choose k (by omega : 2*k ≤ b+k))).trans hu
  refine ⟨hu,?_⟩
  calc
    _ ≤ k * (4 * k * k.centralBinom ^ 2) := Nat.mul_le_mul_left _ (central hk)
    _ = 4 * (k * k.centralBinom) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hl 2)

theorem early (a k : ℕ) : lcmInterval a k ≤ 4 ^ (a + k) := by
  have hd : lcmInterval a k ∣ Nat.lcmUpto (a + k) := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    exact Cross.upto (by omega : 0 < i) hr
  exact (Nat.le_of_dvd (Nat.lcmUpto_pos _) hd).trans (lcmUpto_le_four_pow _)

/-- 在整个单侧比较分支上同时限制长度和晚段起点。 -/
theorem bound (hk : 0 < k) (hd : a + k ≤ b)
    (hle : lcmInterval b k ≤ lcmInterval a k) :
    k ≤ 4 * 16 ^ a ∧ b < 4 * (a + k) := by
  obtain ⟨hc,hb⟩ := lower hk (show k ≤ b by omega)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < 16 ^ k by positivity)
    refine hb.trans ((Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left (hle.trans (early _ _)) 2)).trans_eq ?_)
    rw [show 16 = 4 ^ 2 by decide,← pow_mul,← pow_mul,← pow_mul]
    rw [mul_assoc,← pow_add]
    congr 2
    ring
  have hh : (b+k).choose k ≤ 4 ^ k * (a+k).choose k :=
    ((Nat.le_mul_of_pos_left _ hk).trans hc).trans (hle.trans (QuotientHeights.bound _ _))
  have hm : (b+1) ^ k ≤ (4 * (a+k)) ^ k := calc
    _ ≤ prodI b k := pow_le_prodI _ _
    _ ≤ 4 ^ k * prodI a k := by
      rw [prodI_eq_factorial_mul_choose,prodI_eq_factorial_mul_choose,mul_left_comm (4 ^ k)]
      exact Nat.mul_le_mul_left _ hh
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (prodI_le_pow _ _)
  exact (Nat.pow_le_pow_iff_left hk.ne').mp hm

def window (N : ℕ) :=
  (range (N+1)) ×ˢ (Ioc 0 (4 * 16 ^ N)) ×ˢ range (4 * (N + 4 * 16 ^ N))

theorem member (ha : a ≤ N) (hk : 0 < k) (hd : a + k ≤ b)
    (hle : lcmInterval b k ≤ lcmInterval a k) :
    (a,k,b) ∈ window N := by
  obtain ⟨h₁,h₂⟩ := bound hk hd hle
  have ht := h₁.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) ha))
  simp only [window,mem_product,mem_range,mem_Ioc]
  omega

theorem finite (N : ℕ) :
    (∀ a k b : ℕ, a ≤ N → 0 < k → a + k ≤ b → lcmInterval a k ≠ lcmInterval b k) ↔
    ∀ x ∈ window N, x.1 + x.2.1 ≤ x.2.2 →
      lcmInterval x.1 x.2.1 ≠ lcmInterval x.2.2 x.2.1 := by
  constructor
  · rintro h ⟨a,k,b⟩ hx
    simp only [window,mem_product,mem_range,mem_Ioc] at hx
    exact h a k b (by omega) (by omega)
  intro h a k b ha hk hd he
  exact h (a,k,b) (member ha hk hd he.ge) hd he

end Erdos677.RelayBox
