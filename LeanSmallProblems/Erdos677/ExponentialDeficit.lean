module

public import LeanSmallProblems.Erdos677.SieveHeight
public import LeanSmallProblems.Erdos677.MissingRows

/-!
# 整个高度区间内的指数缺额

小高度用相邻两个最小公倍数的比值，中间高度用方向总和。两段最小公倍数
无须满足任何整除假设。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Filter Finset

variable {m n k E : ℕ}

def gap (m n k : ℕ) := lcmInterval m k / common m n k

theorem gap_dvd : gap m n k ∣ E ↔ lcmInterval m k ∣ lcmInterval n k * E :=
  Packets.outside_iff (lcmInterval_pos n k)

/-- 整个右段新引入的全局素数幂层也必须由 E 吸收。 -/
theorem prefix_gain (hm : n + k ≤ m) (he : gap m n k ∣ E) :
    Nat.lcmUpto (m + k) ∣ Nat.lcmUpto m * E := by
  have hd : lcmInterval n k ∣ Nat.lcmUpto m := by
    apply Finset.lcm_dvd
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact Cross.upto (by omega : 0 < x) (hu.trans hm)
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  by_cases h : x ≤ m
  · exact dvd_mul_of_dvd_left (Cross.upto hl h) _
  exact ((dvd_lcmInterval (by omega : m < x) (by simpa using hu : x ≤ m+k)).trans
    (gap_dvd.mp he)).trans (Nat.mul_dvd_mul_right hd E)

/-- 任何固定线性高度内，差额都严格超过 2^k。 -/
theorem linear_gap (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m → m ≤ C * k → 2 ^ k < gap m n k := by
  have hl : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    linarith
  let ε := (1 - Real.log 2) / (2*(C : ℝ)+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hl) (by positivity)
  have he : ε * (2*(C:ℝ)+1) = 1 - Real.log 2 := div_mul_cancel₀ _ (by positivity)
  have h := Nat.tendsto_log_lcmUpto_div_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((h.eventually_const_lt
    (show 1-ε < 1 by linarith)).and (h.eventually_lt_const (show 1 < 1+ε by linarith)))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with k hk hk'
  intro m n hm hc
  have ht : 0 < m := by omega
  have hm' : (0:ℝ) < m := by positivity
  have h₁ := (lt_div_iff₀ (by positivity : (0:ℝ) < ↑(m+k))).mp (hK (m+k) (by omega)).1
  have h₂ := (div_lt_iff₀ hm').mp (hK m (by omega)).2
  by_contra! hn
  have hd : Nat.lcmUpto (m+k) ≤ Nat.lcmUpto m * 2^k := by
    have hp := Nat.pos_of_dvd_of_pos (show gap m n k ∣ lcmInterval m k from
      Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (lcmInterval_pos m k)
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hp)
      (prefix_gain hm dvd_rfl)).trans (Nat.mul_le_mul_left _ hn)
  have ha : (0:ℝ) < Nat.lcmUpto (m+k) := by exact_mod_cast Nat.lcmUpto_pos _
  have hb : (0:ℝ) < Nat.lcmUpto m := by exact_mod_cast Nat.lcmUpto_pos _
  have hu := Real.log_le_log ha (show (Nat.lcmUpto (m+k):ℝ) ≤
    (Nat.lcmUpto m:ℝ)*2^k by exact_mod_cast hd)
  rw [Real.log_mul hb.ne' (by positivity),Real.log_pow] at hu
  have hv : (m:ℝ) ≤ (C:ℝ)*k := by exact_mod_cast hc
  rw [Nat.cast_add] at h₁
  linarith only [h₁,h₂,hu,mul_le_mul_of_nonneg_left hv hε.le,congrArg (· * (k:ℝ)) he]

private theorem gap_quadratic (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m → gap m n k ≤ 2 ^ k → C * k ^ 2 < m := by
  let b := 32 * (C + 1)
  filter_upwards [linear_gap (729*4^(4*b)*2^4),eventually_ge_atTop 8] with k hg hk
  intro m n hm he
  have hl : 729 * 4^(4*b)*k*2^4 < m := by
    rw [mul_right_comm _ k]
    exact lt_of_not_ge fun h ↦ he.not_gt (hg m n hm h)
  have hb : 16 ≤ b := by unfold b; omega
  have hh : (b*k)^2 < 32*(m+k) := lt_of_not_ge fun h ↦ he.not_gt (deficit hk hm hb hl h)
  have h₁ : 32*(C+1) ≤ b^2 := Nat.le_self_pow (by decide) b
  rw [mul_pow] at hh
  have h₂ : k ≤ k^2 := Nat.le_self_pow (by decide) _
  nlinarith only [h₂,(Nat.mul_le_mul_right (k^2) h₁).trans_lt hh]

theorem exponential :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      32 * (m + k) ≤ (Nat.log 256 k * k) ^ 2 → 2 ^ k < gap m n k := by
  filter_upwards [gap_quadratic (729*2^4),eventually_ge_atTop 8,
    eventually_ge_atTop (256^16)] with k hg hk hb
  intro m n hm hu
  by_contra! he
  have h₁ : 16 ≤ Nat.log 256 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hb
  have h₂ : 4 ^ (4 * Nat.log 256 k) ≤ k := by
    rw [pow_mul]
    exact Nat.pow_log_le_self 256 (by omega)
  apply he.not_gt
  refine deficit hk hm h₁ (J := 2) ?_ hu
  apply lt_of_le_of_lt _ (hg m n hm he)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 729 h₂))).trans
  exact le_of_eq (by ring)

/-- 任意指定的整数 E 与剩余行必须合力吸收全部缺额。 -/
theorem row_gap (m n k E : ℕ) :
    gap m n k ∣ E * ∏ x ∈ missing m n k E, x := by
  rw [gap_dvd]
  apply Finset.lcm_dvd
  intro x hx
  by_cases hd : x ∣ Nat.lcm (lcmInterval n k) E
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (hd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_prod_of_mem id (show x ∈ missing m n k E from mem_filter.mpr ⟨hx,hd⟩)) _) _

theorem many_rows :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      32 * (m + k) ≤ (Nat.log 256 k * k) ^ 2 →
      ∀ E : ℕ, 0 < E → 2 ^ k < E * (m + k) ^ #(missing m n k E) := by
  filter_upwards [exponential] with k hg
  intro m n hm hu E he
  have hx : ∀ x ∈ missing m n k E, m < x ∧ x ≤ m+k :=
    fun _ h ↦ mem_Ioc.mp (mem_filter.mp h).1
  have hp : 0 < ∏ x ∈ missing m n k E, x :=
    prod_pos fun x h ↦ Nat.zero_lt_of_lt (hx x h).1
  apply (hg m n hm hu).trans_le
  exact (Nat.le_of_dvd (Nat.mul_pos he hp) (row_gap m n k E)).trans
    (Nat.mul_le_mul_left E (prod_le_pow_card _ _ _ fun x h ↦ (hx x h).2))

end Erdos677.Alignment.Sieve
