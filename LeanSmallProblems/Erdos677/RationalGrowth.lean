module

public import LeanSmallProblems.Erdos677.RationalHeight

/-!
# 有理倍带的分母必须随长度增长

将真实共同部分的高度二择一接到两笔损耗的联合上界。
本文件不预设两段最小公倍数有任何整除关系。
-/

@[expose] public section
namespace Erdos677.RationalGrowth
open Filter OrderLoss RationalHeight

variable {x y k a b D : ℕ}

theorem split (hk : 8 ≤ k) (hm : x + k ≤ y) (hs : budget x y k) (hb : 16 ≤ b) :
    y ≤ 729 * 4 ^ (4 * b) * k ∨ (b * k) ^ 2 < 32 * (y + k) := by
  have h : (y + 1) ^ k ≤ (k * 1) ^ k * Alignment.Sieve.common y x k := by
    rw [mul_one]
    exact ((pow_le_prodI y k).trans hs).trans (Nat.mul_le_mul_right _
      ((Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)))
  simpa only [one_pow, mul_one] using Alignment.Sieve.tolerant hk hm hb h

theorem quadratic :
    ∀ᶠ k : ℕ in atTop, ∀ x y, x + k ≤ y → budget x y k → 729 * k ^ 2 < y := by
  obtain ⟨K,hK⟩ := OrderLimit.bounded (729 * 4 ^ (4 * 160))
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 8] with k hk hk'
  intro x y hm hs
  have hh := (split hk' hm hs (by decide : 16 ≤ 160)).resolve_left
    (fun h => hK k hk x y hm h hs)
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]

theorem growth :
    ∀ᶠ k : ℕ in atTop, ∀ x y, x + k ≤ y → budget x y k →
      (Nat.log 256 k * k) ^ 2 < 32 * (y + k) := by
  filter_upwards [quadratic, eventually_ge_atTop 8, eventually_ge_atTop (256 ^ 16)]
    with k hq hk ht
  intro x y hm hs
  have hb := (Nat.le_log_iff_pow_le (by decide : 1 < 256) (by omega : k ≠ 0)).mpr ht
  apply (split hk hm hs hb).resolve_left
  have hl : 4 ^ (4 * Nat.log 256 k) ≤ k := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 256 (by omega)
  have hh := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 729 hl)
  rw [mul_assoc 729 k, ← sq] at hh
  exact (hh.trans_lt (hq x y hm hs)).not_ge

/-- 先统一选择长度阈值，然后分母可以任意依赖于长度与两个起点。 -/
theorem moving :
    ∀ᶠ k : ℕ in atTop, ∀ x y a b : ℕ, x + k ≤ y → budget x y k →
      0 < a → 0 < b → band x y k a b →
      k * (Nat.log 256 k) ^ 2 < 32 * (cap b + 1) := by
  filter_upwards [growth, eventually_ge_atTop 2] with k hg hk
  intro x y a b hm hs ha hb hw
  have hh := height hk hm hs ha hb le_rfl hw
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  calc
    _ = (Nat.log 256 k * k) ^ 2 := by ring
    _ < 32 * (y + k) := hg x y hm hs
    _ ≤ _ := by nlinarith

/-- 一个与分母无关的长度常数，外加分母的显式函数。 -/
theorem box :
    ∃ K : ℕ, ∀ k x y a b D : ℕ, 2 ≤ k → x + k ≤ y → budget x y k →
      0 < a → 0 < b → b ≤ D → band x y k a b →
      k < max K (cap D) ∧ y < max K (cap D) * cap D := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp quadratic
  refine ⟨K,?_⟩
  intro k x y a b D hk hm hs ha hb hd hw
  have h := height hk hm hs ha hb hd hw
  have hk' : k < max K (cap D) := by
    by_contra! he
    have h₁ := hK k (by omega) x y hm hs
    have h₂ := Nat.mul_le_mul_left k (show cap D ≤ k by omega)
    nlinarith
  exact ⟨hk', h.trans_le (Nat.mul_le_mul_right _ hk'.le)⟩

end Erdos677.RationalGrowth
