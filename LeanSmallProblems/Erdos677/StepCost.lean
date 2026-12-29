module

public import Mathlib

/-!
# 连续实现的倍数代价

指标从零开始，Y 是连续实现的首项。只要求给定的列因子整除对应项。
-/

@[expose] public section
namespace Erdos677.StepCost
open Finset

variable {V b : ℕ → ℕ} {k Y : ℕ}

lemma drop {i : ℕ} (hi : V i < V (i + 1))
    (h : V i * b i = Y + i) (h' : V (i + 1) * b (i + 1) = Y + (i + 1))
    (hb : 2 ≤ b (i + 1)) : b (i + 1) < b i := by
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left (V i) hh, Nat.mul_le_mul_right (b (i + 1))
    (show V i + 1 ≤ V (i + 1) from hi)]

lemma staircase (hs : ∀ i, i + 1 < k → V i < V (i + 1))
    (h : ∀ i < k, V i * b i = Y + i) (hb : ∀ i < k, 2 ≤ b i) :
    ∀ i < k, k + 1 - i ≤ b i := by
  have aux (j : ℕ) : ∀ i, i + j + 1 = k → j + 2 ≤ b i := by
    induction j with
    | zero => intro i hi; exact hb i (by omega)
    | succ j ih =>
      intro i hi
      have h₁ := ih (i + 1) (by omega)
      have h₂ := drop (hs i (by omega)) (h i (by omega))
        (h (i + 1) (by omega)) (hb (i + 1) (by omega))
      omega
  intro i hi
  have hh := aux (k - 1 - i) i (by omega)
  omega

lemma factorial (hb : ∀ i < k, k + 1 - i ≤ b i) :
    (k + 1).factorial ≤ ∏ i ∈ range k, b i := by
  rw [← prod_range_reflect b, Nat.factorial_eq_prod_range_add_one, prod_range_succ',
    zero_add, mul_one]
  apply prod_le_prod
  intro i hi
  rw [mem_range] at hi
  have := hb (k - 1 - i) (by omega)
  omega

theorem alternative (hk : 0 < k) (hy : 0 < Y)
    (hs : ∀ i, i + 1 < k → V i < V (i + 1))
    (hn : ∀ i < k, V i < 2 * V 0)
    (h : ∀ i < k, V i * b i = Y + i) :
    (∀ i < k, b i = 1) ∨
      ((∀ i < k, k + 1 - i ≤ b i) ∧ (k + 1).factorial ≤ ∏ i ∈ range k, b i) := by
  have hp (i) (hi : i < k) : 0 < b i := by
    by_contra! hh
    have hf := h i hi
    rw [show b i = 0 by omega,mul_zero] at hf
    omega
  have hz := h 0 hk
  by_cases h₀ : b 0 = 1
  · left
    intro i
    induction i with
    | zero => exact fun _ => h₀
    | succ i ih =>
      intro hi
      by_contra he
      have h₂ := drop (hs i hi) (h i (by omega)) (h (i + 1) hi)
        (by have := hp (i + 1) hi; omega)
      have := ih (by omega)
      have := hp (i + 1) hi
      omega
  · right
    have hh : 2 * V 0 ≤ Y := by nlinarith [hp 0 hk, show 2 ≤ b 0 by have := hp 0 hk; omega]
    have hb (i) (hi : i < k) : 2 ≤ b i := by
      have h₁ := h i hi
      have h₂ := hn i hi
      have := hp i hi
      by_contra! hlt
      rw [show b i = 1 by omega,mul_one] at h₁
      omega
    exact ⟨staircase hs h hb,factorial (staircase hs h hb)⟩

theorem rigid (hk : 0 < k) (hy : 0 < Y)
    (hs : ∀ i, i + 1 < k → V i < V (i + 1))
    (hn : ∀ i < k, V i < 2 * V 0)
    (hd : ∀ i < k, V i ∣ Y + i)
    (hm : (∏ i ∈ range k, (Y + i)) < (k + 1).factorial * ∏ i ∈ range k, V i) :
    ∀ i < k, V i = Y + i := by
  let b := fun i => (Y + i) / V i
  have hf (i) (hi : i < k) : V i * b i = Y + i := Nat.mul_div_cancel' (hd i hi)
  rcases alternative hk hy hs hn hf with hb|hb
  · intro i hi
    simpa only [hb i hi,mul_one] using hf i hi
  exfalso
  apply hm.not_ge
  rw [mul_comm]
  apply (Nat.mul_le_mul_left _ hb.2).trans
  rw [← prod_mul_distrib]
  exact le_of_eq (prod_congr rfl fun i hi => hf i (mem_range.mp hi))

end Erdos677.StepCost
