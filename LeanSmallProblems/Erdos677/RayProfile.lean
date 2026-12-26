module

public import LeanSmallProblems.Erdos677.RayMoment

/-!
# 约化尺度上各素数的可行指数

用一次最大公因数等式把四个变量压缩为分段等式。
低层为区间，高层至多一个指数。这里刻画的是该等式本身的全部解。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {m n k p q g J w H : ℕ}

def allowedExponent (j h a : ℕ) : Prop :=
  (2 * a ≤ h ∧ 4 * a ≤ j) ∨ (h < 2 * a ∧ j = 2 * a + h)

/-- 每个指数的最优上限，高层有解时不与低层混淆。 -/
def maxExponent (j h : ℕ) : ℕ :=
  if 2 * h < j ∧ (j - h) % 2 = 0 then (j - h) / 2 else min (h / 2) (j / 4)

theorem exponent_iff (j h a : ℕ) :
    min j (4 * a) = 2 * a + min h (2 * a) ↔ allowedExponent j h a := by
  unfold allowedExponent
  omega

theorem max_exponent (j h : ℕ) :
    allowedExponent j h (maxExponent j h) ∧
      ∀ a, allowedExponent j h a → a ≤ maxExponent j h := by
  unfold allowedExponent maxExponent
  split <;> constructor
  · omega
  · intro a ha; omega
  · omega
  · intro a ha; omega

theorem offsetMoment_pos (hk : 2 ≤ k) : 0 < offsetMoment k := by
  have hi : 1 ∈ Ioc 0 (k / 2) := mem_Ioc.mpr (by omega)
  apply lt_of_lt_of_le _ (single_le_sum (f := fun i ↦ offsetQuot k i ^ 2)
    (fun _ _ ↦ Nat.zero_le _) hi)
  apply pow_pos
  exact Nat.div_pos (Nat.le_of_dvd (offsetLcm_pos k)
    (Finset.dvd_lcm (f := fun i ↦ k + 1 - 2 * i) hi)) (by omega)

theorem profile_iff (hj : 0 < J) (hw : 0 < w) (hh : 0 < H) :
    J.gcd ((w ^ 2) ^ 2) = w ^ 2 * H.gcd (w ^ 2) ↔
    ∀ l, Nat.Prime l →
      allowedExponent (J.factorization l) (H.factorization l) (w.factorization l) := by
  have h₂ := pow_pos hw 2
  have h₄ := pow_pos h₂ 2
  have h₁ := Nat.gcd_pos_of_pos_left ((w ^ 2) ^ 2) hj
  have h₃ := Nat.gcd_pos_of_pos_left (w ^ 2) hh
  have hm := Nat.mul_pos h₂ h₃
  have val (l : ℕ) :
      (J.gcd ((w ^ 2) ^ 2)).factorization l = (w ^ 2 * H.gcd (w ^ 2)).factorization l ↔
        allowedExponent (J.factorization l) (H.factorization l) (w.factorization l) := by
    rw [Nat.factorization_gcd hj.ne' h₄.ne', Nat.factorization_mul h₂.ne' h₃.ne',
      Nat.factorization_gcd hh.ne' h₂.ne', ← exponent_iff]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, Finsupp.inf_apply,
      Finsupp.add_apply, smul_eq_mul]
    rw [← mul_assoc]
    norm_num
  constructor
  · intro h l _
    exact (val l).mp (by rw [h])
  · intro h
    apply Nat.dvd_antisymm
    · rw [← Nat.factorization_prime_le_iff_dvd h₁.ne' hm.ne']
      exact fun l hl ↦ ((val l).mpr (h l hl)).le
    · rw [← Nat.factorization_prime_le_iff_dvd hm.ne' h₁.ne']
      exact fun l hl ↦ ((val l).mpr (h l hl)).ge

theorem stripped_pos (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    0 < strippedDiff k (coef n m k) (coef m n k) p q := by
  have hr : 0 < residual k (coef n m k) (coef m n k) p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm he hx hy (by omega))
  exact Nat.div_pos (Nat.gcd_le_left _ hr) (Nat.gcd_pos_of_pos_left _ hr)

theorem collision_profile (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) (l : ℕ) (hl : Nat.Prime l) :
    allowedExponent (Nat.factorization (strippedDiff k (coef n m k) (coef m n k) p q) l)
      ((offsetMoment k).factorization l) ((reducedScale g k).factorization l) := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  exact (profile_iff (stripped_pos hk hm he hx hy) (reducedScale_pos k hg)
    (offsetMoment_pos (by omega))).mp (moment_exact hk hm he hx hy) l hl

/-- 一次从 J 的有限素支撑同时生成全部素数的最大指数。 -/
noncomputable def exponentMap (J H : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset J.factorization.support
    (fun l ↦ maxExponent (J.factorization l) (H.factorization l)) (by
      intro l h
      apply Finsupp.mem_support_iff.mpr
      intro he
      simp [he, maxExponent] at h)

noncomputable def maxScale (J H : ℕ) := (exponentMap J H).prod fun l e ↦ l ^ e

private theorem exponent_prime (l : ℕ) (hl : l ∈ (exponentMap J H).support) : Nat.Prime l := by
  by_contra h
  rw [Finsupp.mem_support_iff, exponentMap, Finsupp.onFinset_apply,
    Nat.factorization_eq_zero_of_not_prime J h] at hl
  simp [maxExponent] at hl

theorem maxScale_pos (J H : ℕ) : 0 < maxScale J H := by
  unfold maxScale Finsupp.prod
  exact Finset.prod_pos (fun l hl ↦ pow_pos (exponent_prime l hl).pos _)

theorem maxScale_exponent (J H l : ℕ) :
    (maxScale J H).factorization l = maxExponent (J.factorization l) (H.factorization l) := by
  unfold maxScale
  rw [Nat.factorization_prod_pow_eq_self exponent_prime]
  exact Finsupp.onFinset_apply

/-- 最大尺度本身满足公因数等式，并且每个正整数解都整除它。 -/
theorem maxScale_spec (hj : 0 < J) (hh : 0 < H) :
    J.gcd ((maxScale J H ^ 2) ^ 2) = maxScale J H ^ 2 * H.gcd (maxScale J H ^ 2) ∧
    ∀ w : ℕ, 0 < w → J.gcd ((w ^ 2) ^ 2) = w ^ 2 * H.gcd (w ^ 2) → w ∣ maxScale J H := by
  constructor
  · rw [profile_iff hj (maxScale_pos J H) hh]
    intro l _
    rw [maxScale_exponent]
    exact (max_exponent _ _).1
  · intro w hw h
    rw [← Nat.factorization_prime_le_iff_dvd hw.ne' (maxScale_pos J H).ne']
    intro l hl
    rw [maxScale_exponent]
    exact (max_exponent _ _).2 _ ((profile_iff hj hw hh).mp h l hl)

noncomputable def scaleCap (k A B p q : ℕ) :=
  budgetCore k A B * maxScale (strippedDiff k A B p q) (offsetMoment k)

theorem scaleCap_pos (k A B p q : ℕ) : 0 < scaleCap k A B p q :=
  Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (offsetLcm_pos k)) (maxScale_pos _ _)

/-- 只由方向、长度和周期系数确定，包含低层和高层的所有可能组合。 -/
theorem scale_dvd_cap (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    g ∣ scaleCap k (coef n m k) (coef m n k) p q := by
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have h := (maxScale_spec (stripped_pos hk hm he hx hy) (offsetMoment_pos (by omega))).2
    _ (reducedScale_pos k hg) (moment_exact hk hm he hx hy)
  have hc := Nat.mul_dvd_mul (budget_core_share (by omega) (by omega) hx hy) h
  rwa [reducedScale, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hc

end Erdos677.Ray
