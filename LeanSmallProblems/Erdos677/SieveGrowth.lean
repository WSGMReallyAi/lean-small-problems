module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 从高度二择一到统一渐近下界
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Filter

def Dichotomy : Prop :=
  ∀ {m n k b : ℕ}, 8 ≤ k → n + k ≤ m → lcmInterval m k ∣ lcmInterval n k →
    16 ≤ b → m ≤ 729 * 4 ^ (4 * b) * k ∨ (b * k) ^ 2 < 32 * (m + k)

/-- 弱素数定理排除任意固定线性高度。阈值与两起点无关。 -/
theorem above_linear (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      lcmInterval m k ∣ lcmInterval n k → C * k < m := by
  have hε : 0 < (1 : ℝ) / (C + 1) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc hε)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop N)]
    with k hk
  intro m n hm hd
  by_contra! h
  have hmk : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
  obtain ⟨p,hp,h₁,h₂⟩ := hN m (le_trans hk hmk)
  have hv : (m : ℝ) ≤ (C+1 : ℝ)*k := by
    have hh : (m : ℝ) ≤ (C : ℝ)*k := by exact_mod_cast h
    linarith
  have he : (1 : ℝ)/(C+1)*m ≤ k := by
    rw [div_mul_eq_mul_div, one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact hv
  have hx : m < p := by exact_mod_cast h₁
  have hy : p ≤ m+k := by
    have : (p : ℝ) ≤ (m : ℝ)+k := by linarith
    exact_mod_cast this
  have hpp : IsPrimePow p := (isPrimePow_nat_iff _).mpr ⟨p,1,hp,one_pos,by simp⟩
  exact lcmInterval_not_dvd_of_isPrimePow hpp (Finset.mem_Ioc.mpr ⟨hx,hy⟩)
    (lt_of_le_of_lt hm hx) hd

/-- 先取固定参数，越过任意给定的二次高度。 -/
theorem above_quadratic (h : Dichotomy) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      lcmInterval m k ∣ lcmInterval n k → C * k ^ 2 < m := by
  let b := 32 * (C + 1)
  filter_upwards [above_linear (729 * 4 ^ (4*b)),eventually_ge_atTop 8] with k hL hk
  intro m n hm hd
  have hb : 16 ≤ b := by unfold b; omega
  have hh := (h hk hm hd hb).resolve_left (hL m n hm hd).not_ge
  have h₁ : 32 * (C + 1) ≤ b ^ 2 := Nat.le_self_pow (by decide) b
  have h₂ := Nat.mul_le_mul_right (k^2) h₁
  rw [mul_pow] at hh
  have h₃ : k ≤ k^2 := Nat.le_self_pow (by decide) _
  nlinarith only [h₃, h₂.trans_lt hh]

/-- 使线性分支严格失效的最大自然参数。 -/
def best (m k : ℕ) := Nat.log 256 ((m - 1) / (729 * k))

theorem best_iff {k m b : ℕ} (hk : 0 < k) (hm : 729 * k < m) :
    b ≤ best m k ↔ 729 * 4 ^ (4 * b) * k < m := by
  have hk' : 0 < 729 * k := by positivity
  have hq : 0 < (m-1) / (729*k) := Nat.div_pos (by omega) hk'
  rw [best, Nat.le_log_iff_pow_le (by decide) hq.ne', Nat.le_div_iff_mul_le hk',pow_mul,
    show (4 : ℕ) ^ 4 = 256 by decide, mul_assoc 729, mul_left_comm 729]
  omega

/-- 参数达到门槛后，可以直接使用由两变量共同决定的最大值。 -/
theorem adaptive (h : Dichotomy) {m n k : ℕ} (hk : 8 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ha : 729 * 4 ^ (4 * 16) * k < m) :
    (best m k * k) ^ 2 < 32 * (m + k) := by
  have h₁ : 729 * k < m :=
    (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right _ (by positivity))).trans_lt ha
  have h₂ := (best_iff (by omega) h₁).mpr ha
  exact (h hk hm hd h₂).resolve_left ((best_iff (by omega) h₁).mp le_rfl).not_ge

/-- 二次高度一旦超过 729 倍，就能取随长度变化的对数参数。 -/
theorem logarithmic (h : Dichotomy) {m n k : ℕ} (hk : 8 ≤ k)
    (hb : 16 ≤ Nat.log 256 k) (hm : n + k ≤ m)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hL : 729 * k ^ 2 < m) :
    (Nat.log 256 k * k) ^ 2 < 32 * (m + k) := by
  apply (h hk hm hd hb).resolve_left
  have ht : 4 ^ (4 * Nat.log 256 k) ≤ k := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 256 (by omega)
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 729 ht)
  rw [mul_assoc 729 k, ← sq] at h₁
  exact (h₁.trans_lt hL).not_ge

/-- 在所有足够大的长度上，全部起点满足显式的平方对数下界。 -/
theorem growth (h : Dichotomy) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      lcmInterval m k ∣ lcmInterval n k → (Nat.log 256 k * k) ^ 2 < 32 * (m + k) := by
  filter_upwards [above_quadratic h 729,eventually_ge_atTop 8,
    eventually_ge_atTop (256 ^ 16)] with k hL hk h₁₆
  intro m n hm hd
  exact logarithmic h hk ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h₁₆)
    hm hd (hL m n hm hd)

end Erdos677.Alignment.Sieve
