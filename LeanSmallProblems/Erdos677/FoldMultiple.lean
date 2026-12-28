module

public import LeanSmallProblems.Erdos677.FoldRange
public import LeanSmallProblems.Erdos677.EscapePeriod

/-!
# 一整族无法靠有限素数匹配和损耗严格增长排除的间距

对任意 k ≥ 6 与任意正偶数 t ≤ k/2，间距 tk 在任意高度以上都留下起点。
这里只讨论指定的检验。并未推出这些起点会给出相同的最小公倍数。
-/

@[expose] public section
namespace Erdos677.FoldMultiple
open Finset ShiftPeak ShiftRatio ShiftBinary FoldClass FoldRange FoldScreen
variable {k t s : ℕ}

theorem distinct (hk : 0 < k) (ht : 0 < t) (he : Even t) (hs : folded k (t * k) s) :
    k ≠ s := by
  rintro rfl
  have h (u : ℕ) (hu : Odd u) (hd : 2 * top k ∣ u * k) : False := by
    have hh : top k ∣ u * k := (dvd_mul_left _ _).trans hd
    have hc : (top k).Coprime u := (Nat.coprime_two_left.mpr hu).pow_left _
    exact (span hk).1.not_ge (Nat.le_of_dvd hk (hc.dvd_of_dvd_mul_left hh))
  obtain ⟨a,ha⟩ := he
  rcases hs.2 with hv|hv
  · have hh := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left k ht)).mp hv.symm
    apply h (t - 1) ⟨a - 1,by omega⟩
    rwa [Nat.sub_mul,one_mul]
  apply h (t + 1) ⟨a,by omega⟩
  rw [Nat.succ_mul t k]
  exact Nat.modEq_zero_iff_dvd.mp hv

theorem missing (hk : 6 ≤ k) (ht : 0 < t) (hl : 2 * t ≤ k) : ¬modulus k ∣ t * k := by
  obtain ⟨p,hp,h₁,h₂⟩ := EscapePeriod.middle (show 5 ≤ k by omega)
  have hv : 5 ≤ p := by rcases hp.eq_two_or_odd with h|h <;> omega
  have he : Nat.log p k = 1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · simpa using h₁.le
    rw [show 1 + 1 = 2 by rfl,pow_two]
    exact h₂.trans_le (Nat.mul_le_mul_right p hp.two_le)
  have hn := EscapePeriod.misses h₁ h₂
  have hm : p ∈ neededPrimes k := by
    rw [neededPrimes,mem_filter,mem_range,he,pow_one]
    refine ⟨by omega,hp,by omega,hn,fun h => ?_⟩
    have hu := h.1
    rw [pow_one] at hu
    have := Nat.mul_le_mul_right p (show 4 ≤ p - 1 by omega)
    omega
  have hd : p ^ Nat.log p k ∣ modulus k :=
    dvd_prod_of_mem (fun x => x ^ Nat.log x k) hm
  rw [he,pow_one] at hd
  intro h
  have := Nat.le_of_dvd ht ((hp.dvd_mul.mp (hd.trans h)).resolve_right hn)
  omega

theorem arbitrary (hk : 6 ≤ k) (ht : 0 < t) (he : Even t) (hl : 2 * t ≤ k)
    {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (H : ℕ) :
    ∃ n, H ≤ n ∧ (∀ p ∈ S, agree n k (t * k) p) ∧ Period.loss n k < Period.loss (n + t * k) k := by
  have hk' : 0 < k := by omega
  obtain ⟨s,hs⟩ := FoldClass.select hk' (t * k)
  have h : survives k (t * k) s :=
    of_not_not fun h => missing hk ht hl (divides (distinct hk' ht he hs) h)
  exact of_survives hk' (Nat.le_mul_of_pos_left k ht) hs h hp H

end Erdos677.FoldMultiple
