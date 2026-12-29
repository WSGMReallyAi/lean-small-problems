module

public import LeanSmallProblems.Erdos677

/-!
# 用早段的乘积控制晚段端点

早段有 n + 1 项。反序配对消除起点下界，模数只需满足两个显式不等式。
-/

@[expose] public section
namespace Erdos677.StepScale
open Finset

variable {n x a b q : ℕ}

lemma period (hn : 0 < n) :
    n ^ 2 ≤ Nat.lcmUpto (n + 1) ∧
    n * (n + 1) ^ 2 ≤ 4 * (n + Nat.lcmUpto (n + 1)) := by
  have hd {j : ℕ} (hj : 0 < j) (hj' : j ≤ n + 1) : j ∣ Nat.lcmUpto (n + 1) := by
    rw [← lcmInterval_zero_eq_lcmUpto, lcmInterval, zero_add]
    exact dvd_lcm (f := id) (mem_Ioc.mpr ⟨hj,hj'⟩)
  have hc : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (by simp)
  have h := hc.mul_dvd_of_dvd_of_dvd (hd hn (by omega)) (hd (by omega) le_rfl)
  have h₁ := Nat.le_of_dvd (Nat.lcmUpto_pos _) h
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst n
  by_cases hz : m = 0
  · subst m
    norm_num
  obtain ⟨c,he⟩ := h
  have hp := Nat.lcmUpto_pos (m + 1 + 1)
  have h₂ := hd (j := m) (by omega) (by omega)
  rw [he] at h₂ hp ⊢
  have h₃ : m ∣ 2 * c := by
    rw [show (m + 1) * (m + 1 + 1) * c = 2 * c + m * ((m + 3) * c) by ring] at h₂
    exact (Nat.dvd_add_iff_left (dvd_mul_right m _)).mpr h₂
  have hl : m ≤ 2 * c := Nat.le_of_dvd (by by_contra! hh; simp [show c = 0 by omega] at hp) h₃
  nlinarith [Nat.mul_le_mul_left ((m + 1) * (m + 1 + 1)) hl,
    Nat.mul_le_mul_left (m + 1) (Nat.zero_le (m ^ 2))]

lemma pair (hn : n * (n + 1) ^ 2 ≤ 4 * (n + q)) (ha : 0 < a)
    {i : ℕ} (hi : i < n) :
    n * ((n - i) * (a + i)) ≤ (n + q) * a := by
  have hi' : a + i ≤ (i + 1) * a := by nlinarith
  have hm : 4 * ((n - i) * (i + 1)) ≤ (n + 1) ^ 2 := by
    rw [show n + 1 = (n - i) + (i + 1) by omega]
    generalize n - i = u, i + 1 = v
    zify
    nlinarith [sq_nonneg ((u : ℤ) - v)]
  calc
    _ ≤ n * ((n - i) * ((i + 1) * a)) := by gcongr
    _ = n * ((n - i) * (i + 1)) * a := by ring
    _ ≤ _ := Nat.mul_le_mul_right a (by nlinarith [Nat.mul_le_mul_left n hm])

lemma scale (hq : n ^ 2 ≤ q) (hq' : n * (n + 1) ^ 2 ≤ 4 * (n + q)) (ha : 0 < a)
    (hs : b ^ (n + 1) ≤ n.factorial * ∏ i ∈ range (n + 1), (a + i)) :
    n * b ≤ (n + q) * a := by
  have h₁ : n.factorial = ∏ i ∈ range n, (n - i) := by
    rw [Nat.factorial_eq_prod_range_add_one, ← prod_range_reflect (fun j => j + 1)]
    apply prod_congr rfl
    intro i hi
    simp only [mem_range] at hi
    omega
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero n)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [prod_range_succ, ← mul_assoc n.factorial, h₁, ← prod_mul_distrib,
    pow_succ, pow_succ, mul_mul_mul_comm]
  apply Nat.mul_le_mul
  · rw [← card_range n, ← prod_const, ← prod_const]
    simp only [card_range, ← prod_mul_distrib]
    exact prod_le_prod fun i hi => pair hq' ha (mem_range.mp hi)
  · nlinarith [Nat.mul_le_mul_left (n ^ 2) ha]

theorem fromMass (hn : 0 < n) (hs : b ^ (n + 1) ≤ n.factorial * lcmInterval x (n + 1)) :
    n * b ≤ (n + Nat.lcmUpto (n + 1)) * (x + 1) := by
  apply scale (period hn).1 (period hn).2 (Nat.succ_pos x)
  apply hs.trans
  apply Nat.mul_le_mul_left
  rw [← prod_Ioc_eq_prod_range]
  exact Nat.le_of_dvd (prod_Ioc_pos _ _) (lcmInterval_dvd_prod _ _)

end Erdos677.StepScale
