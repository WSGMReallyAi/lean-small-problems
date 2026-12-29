module

public import LeanSmallProblems.Erdos677.SymbolOverlap
public import LeanSmallProblems.Erdos677.ReturnRate

/-!
# 同一损耗比下分处两种比较方向的高度带

选 2j 为替换的右端点，j 为不超过 k 的最大奇数。
-/

@[expose] public section
namespace Erdos677.GapSeed
open Finset Period

variable {k a x d u : ℕ}

theorem seed (hk : 4 ≤ k) :
    ∃ u, k ≤ u + 1 + 2 ∧ u + 1 ≤ k ∧ lcmInterval (u + 1) k = lcmInterval u k := by
  obtain ⟨j, hj, hl, ho⟩ : ∃ j, k ≤ j + 1 ∧ j ≤ k ∧ Odd j := by
    rcases Nat.even_or_odd k with ⟨b, hb⟩ | h
    · exact ⟨k - 1, by omega, by omega, b - 1, by omega⟩
    exact ⟨k, by omega, le_rfl, h⟩
  let u := 2 * j - k - 1
  have he : u + 1 + k = 2 * j := by unfold u; omega
  refine ⟨u, by omega, by omega, Nat.dvd_antisymm ?_ ?_⟩
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    change i ∣ lcmInterval u k
    by_cases hi' : i ≤ u + k
    · exact dvd_lcmInterval (by omega) hi'
    rw [show i = 2 * j by omega]
    apply ho.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd
    · exact (dvd_mul_right 2 (j - 1)).trans (dvd_lcmInterval (by omega) (by omega))
    exact dvd_lcmInterval (by omega) (by omega)
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
  change i ∣ lcmInterval (u + 1) k
  by_cases hi' : u + 1 < i
  · exact dvd_lcmInterval hi' (by omega)
  exact (dvd_mul_left i 2).trans (dvd_lcmInterval (by omega) (by omega))

lemma rise_power (hk : 4 ≤ k) (ha : 2 ≤ a) :
    (a + k) * (a + 1) ^ k < a * (a + 2) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    nlinarith only [show 2 ≤ a from ha,
      Nat.mul_le_mul_right (a ^ 2) ha, Nat.mul_le_mul_right a ha]
  | succ k hl ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < a + 2))
    have h : (a + k.succ) * (a + 1) ≤ (a + k) * (a + 2) := by
      rw [Nat.succ_eq_add_one]
      nlinarith
    simp only [Nat.succ_eq_add_one] at h ⊢
    convert Nat.mul_le_mul_right ((a + 1) ^ k) h using 1 <;> ring

lemma fall_power (hk : 3 ≤ k) (ha : 0 < a) :
    a * (a + k - 2 + 1) ^ k < (a + k) * (a + k - 2) ^ k := by
  induction k, hk using Nat.le_induction generalizing a with
  | base =>
    rw [show a + 3 - 2 = a + 1 by omega]
    nlinarith
  | succ k hl ih =>
    let c := a + 1 + k - 2
    rw [show a + k.succ = a + 1 + k by omega, pow_succ, pow_succ, ← mul_assoc (a + 1 + k)]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right (ih (show 0 < a + 1 by omega))
      (show 0 < c by unfold c; omega))
    have h : a * (c + 1) ≤ (a + 1) * c := by
      have : a ≤ c := by unfold c; omega
      nlinarith
    convert Nat.mul_le_mul_right ((c + 1) ^ k) h using 1 <;> unfold c <;> ring

lemma ratio (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : loss x k = loss u k) (hy : loss (x + d) k = loss (u + 1) k) :
    (u + 1) * loss (x + d) k = (u + 1 + k) * loss x k := by
  have hh := SymbolOverlap.shift u k
  rw [← recover, ← recover, he] at hh
  rw [hx, hy]
  apply Nat.eq_of_mul_eq_mul_right (lcmInterval_pos u k)
  linear_combination hh

theorem rise (hk : 4 ≤ k) (ha : 2 ≤ a)
    (hr : a * loss (x + d) k = (a + k) * loss x k)
    (hx : x + k < (a + 1) * d) :
    lcmInterval x k < lcmInterval (x + d) k := by
  have hh := ReturnRate.rising_product (p := a + 1) (q := 1)
    (by simpa using hx.le : 1 * (x + k) ≤ (a + 1) * d)
  rw [← recover, ← recover, show a + 1 + 1 = a + 2 by omega] at hh
  have hu := Nat.mul_lt_mul_of_pos_right (rise_power hk ha) (loss_pos x k)
  rw [mul_right_comm (a + k), ← hr] at hu
  by_contra! h
  have hv := Nat.mul_lt_mul_of_pos_right hu (lcmInterval_pos x k)
  have hw := Nat.mul_le_mul_left ((a + 1) ^ k * loss (x + d) k) h
  nlinarith only [hv, Nat.mul_le_mul_left a hh, Nat.mul_le_mul_left a hw]

theorem fall (hk : 4 ≤ k) (ha : 0 < a)
    (hr : a * loss (x + d) k = (a + k) * loss x k)
    (hx : (a + k - 2) * d < x + 1) :
    lcmInterval (x + d) k < lcmInterval x k := by
  have hh := ReturnRate.falling_product (by omega : 0 < k) (p := a + k - 2) (q := 1)
    (by simpa using hx : (a + k - 2) * d < 1 * (x + 1))
  rw [← recover, ← recover] at hh
  have hu := Nat.mul_lt_mul_of_pos_right (fall_power (by omega : 3 ≤ k) ha) (loss_pos x k)
  rw [mul_right_comm (a + k), ← hr] at hu
  by_contra! h
  have hv := Nat.mul_lt_mul_of_pos_right hu (lcmInterval_pos x k)
  have hw := Nat.mul_le_mul_left ((a + k - 2) ^ k * loss (x + d) k) h
  nlinarith only [hv, Nat.mul_lt_mul_of_pos_left hh ha, Nat.mul_le_mul_left a hw]

end Erdos677.GapSeed
