module

public import LeanSmallProblems.Erdos677.AbcQuality

/-!
# 有效 abc 的单一指数接口

只要求有理增量 1/r 处的一个乘子。原始根基写成素因子乘积，与外部接口一致。
-/

@[expose] public section
namespace Erdos677.AbcInput
open RatioGap AbcQuality UniqueFactorizationMonoid
variable {a b c r K g W k m n p q : ℕ}

def At (r K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    (c : ℝ) ≤ (K : ℝ) * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + 1 / (r : ℝ))

lemma powered (hr : 0 < r) (hi : At r K) (ha : 0 < a) (hb : 0 < b)
    (he : a + b = c) (hc : a.Coprime b) :
    c ^ r ≤ K ^ r * radical (a * b * c) ^ (r + 1) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg c) (hi _ _ _ ha hb he hc) r
  change (c : ℝ) ^ r ≤ ((K : ℝ) * ((↑(∏ l ∈ (a*b*c).primeFactors, l)) : ℝ) ^
    (1 + 1 / (r : ℝ))) ^ r at h
  have heq : (1 + 1 / (r : ℝ)) * r = ((r + 1 : ℕ) : ℝ) := by
    have : (r : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [← Nat.radical_eq_prod_primeFactors, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    heq, Real.rpow_natCast] at h
  exact_mod_cast h

lemma cancel (hc : 0 < c) {R : ℕ} (hi : c ^ r ≤ K ^ r * R ^ (r + 1))
    (hu : R * g ^ 2 ≤ W * c) : (g ^ 2) ^ (r + 1) ≤ K ^ r * W ^ (r + 1) * c := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hc (n := r))
  calc
    _ ≤ (K ^ r * R^(r + 1)) * (g ^ 2) ^ (r + 1) := Nat.mul_le_mul_right _ hi
    _ = K ^ r * (R * g ^ 2) ^ (r + 1) := by rw [mul_pow, mul_assoc]
    _ ≤ K ^ r * (W * c) ^ (r + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = _ := by rw [mul_pow, pow_succ c]; ring

def factor (k r K : ℕ) := K ^ r * price k ^ (r + 1) * Nat.lcmUpto k * 2^k

theorem center_bound (hr : 0 < r) (hi : At r K) (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    (g ^ 2) ^ (r + 1) ≤ factor k r K * m ^ k := by
  obtain ⟨a,b,c,ha,hb,heq,hcop,_,hu,hq⟩ := quality hk hm he hx hy
  have hh := cancel (by omega : 0 < c) (powered hr hi ha hb heq hcop) hq
  refine hh.trans ((Nat.mul_le_mul_left _ hu).trans_eq ?_)
  rw [factor, mul_pow]
  ring

end Erdos677.AbcInput
