module

public import LeanSmallProblems.Erdos677.RayJoint
public import LeanSmallProblems.Erdos677.RayReduced

/-!
# 排除一个相邻分数区间内的首个候选

左端点被强制后，配对整除给尺度平方的上界，任意第二比例的上界给严格下界。
检验只涉及长度、系数及有理端点。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {m n k a b c d l t g A B : ℕ}

/-- 一次系数差。 -/
def residual (k A B a b : ℕ) := B * b ^ (k % 2) - A * a ^ (k % 2)

/-- 约去偏移后的尺度平方必须整除严格正的系数差。 -/
theorem residual_test (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (hx : center m k = a * g) (hy : center n k = b * g) :
    let Z := residual k (coef n m k) (coef m n k) a b
    0 < Z ∧ reducedScale g k ^ 2 ∣ Z := by
  refine ⟨?_, (reduced_mod hx hy he).dvd'⟩
  have ha : b ≤ a := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show b * g < a * g by rw [← hx, ← hy]; unfold center; omega))
  unfold residual
  rcases Nat.mod_two_eq_zero_or_one k with h₀ | h₁
  · rw [h₀, pow_zero, pow_zero, mul_one, mul_one]
    exact Nat.sub_pos_of_lt (Period.strict (by omega) hm he)
  · rw [h₁, pow_one, pow_one]
    exact Nat.sub_pos_of_lt (h.coefficient_gap (by omega) ha)

/-- 显式尺度平方上界。 -/
theorem scale_upper (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (hx : center m k = a * g) (hy : center n k = b * g) :
    g ^ 2 ≤ offsetLcm k ^ 2 * residual k (coef n m k) (coef m n k) a b := by
  obtain ⟨hp, hd⟩ := residual_test hk hm he h hx hy
  have hh : g.gcd (offsetLcm k) * reducedScale g k = g :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ht := Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.gcd_le_right g (offsetLcm_pos k)) 2) (Nat.le_of_dvd hp hd)
  rwa [← mul_pow, hh] at ht

/-- 任一上端点已经可以排除整个原始中心区间。 -/
theorem Fence.cross_obstruction (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (hs : plainRange k b d (center n k))
    (ht : 0 < t) (hu : (coef m n k) ^ 2 * t ^ k < (coef n m k) ^ 2 * l ^ k)
    (he : lcmInterval m k = lcmInterval n k) :
    (k ^ 2 - 1) * (l - t) <
      3 * (b ^ 2 * l - a ^ 2 * t) *
        (offsetLcm k ^ 2 * residual k (coef n m k) (coef m n k) a b) := by
  obtain ⟨_, hx, hy⟩ := h.force_center hk hm he hs
  have hl := scale_lower hk hm he hx hy ht hu
  have hw := scale_upper hk hm he h hx hy
  have h₁ : t < l := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left (Period.strict (by omega) hm he).le 2
    exact hu.not_ge (Nat.mul_le_mul hh (Nat.pow_le_pow_left hn k))
  have h₂ : a ^ 2 * t < b ^ 2 * l := by
    by_contra! hn
    exact hl.not_ge (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hn)) (Nat.mul_le_mul_left _ h₁.le))
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hw)
  have h₃ := Nat.sub_add_cancel h₂.le
  have h₄ := Nat.sub_add_cancel h₁.le
  let G := rootAt k (coef n m k) (coef m n k) a b
  have h₅ := congrArg (· * (3 * G ^ 2)) h₃
  unfold G at h₅
  linarith only [hl, h₅, congrArg (· * (k ^ 2 - 1)) h₄]

/-- 令第二比例的上端点取第一比例上端点的平方。仅需一对相邻分数。 -/
theorem Fence.edge_obstruction (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (hs : plainRange k b d (center n k)) (he : lcmInterval m k = lcmInterval n k) :
    (k ^ 2 - 1) * (c ^ 2 - d ^ 2) <
      3 * (2 * a * d + 1) *
        (offsetLcm k ^ 2 * residual k (coef n m k) (coef m n k) a b) := by
  have hu := Nat.pow_lt_pow_left h.right (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_mul, pow_mul] at hu
  have hi := h.cross_obstruction hk hm hs (pow_pos h.right_pos 2) hu he
  have hf : b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2 = 2 * a * d + 1 := by
    rw [← mul_pow, ← mul_pow, h.det]
    rw [show (a * d + 1) ^ 2 = 2 * a * d + 1 + (a * d) ^ 2 by ring, Nat.add_sub_cancel]
  rwa [hf] at hi

/-- 所有中心表示都满足同一尺度上界，含未约分表示。 -/
theorem universal_scale (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = a * g) (hy : center n k = b * g) :
    g ^ 2 ≤ offsetLcm k ^ 2 * ((coef m n k - coef n m k) * b ^ (k % 2)) := by
  have ha : b ≤ a := le_of_lt (Nat.lt_of_mul_lt_mul_right
    (show b * g < a * g by rw [← hx, ← hy]; unfold center; omega))
  have hk' : 0 < k := by omega
  have hh := leading ha (true_cross hk (by omega : n < m) (coef_pos n m k)
    ((exact_ratio m n k).mp he) hx hy)
  rw [← pow_mul, ← pow_mul, mul_comm 2 k, pow_mul, pow_mul, ← mul_pow, ← mul_pow] at hh
  have hw := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  have hgap : coef n m k * a < coef m n k * b := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
    rw [hr] at hw ⊢
    rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc] at hw
    by_contra! hu
    exact hw.not_ge (Nat.mul_le_mul hu (Nat.pow_le_pow_left ha r))
  have hz : coef n m k * a ^ (k % 2) < coef m n k * b ^ (k % 2) := by
    rcases Nat.mod_two_eq_zero_or_one k with h₁ | h₂
    · simpa [h₁] using Period.strict hk' hm he
    · simpa [h₂] using hgap
  have hi := Nat.le_of_dvd (Nat.sub_pos_of_lt hz) (reduced_mod hx hy he).dvd'
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.gcd_le_right g (offsetLcm_pos k)) 2) hi
  have hg : g.gcd (offsetLcm k) * reducedScale g k = g :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [← mul_pow, hg] at ht
  apply ht.trans
  apply Nat.mul_le_mul_left
  rw [Nat.sub_mul]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)) _

end Erdos677.Ray
