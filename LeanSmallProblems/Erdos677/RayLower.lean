module

public import LeanSmallProblems.Erdos677.RayExclusion

/-!
# 中心比例不能过于接近目标

无须指定高度带或另一条逼近。将严格二次下界、伯努利不等式和约化配对整除
联立。最后的有理上端点推论只涉及整数。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {k m n p q g a b : ℕ}

private lemma root_gap {r A B : ℝ} (hr : 0 < r) (hb : 0 < B) (he : A * r ^ k = B) :
    2 * r * (B - A) ≤ k * B * (r ^ 2 - 1) := by
  have hh := one_add_mul_le_pow (a := r⁻¹ - 1)
    (by linarith [inv_pos.mpr hr] : -2 ≤ r⁻¹ - 1) k
  rw [show 1 + (r⁻¹ - 1) = r⁻¹ by ring, inv_pow] at hh
  have h₁ : B * (r ^ k)⁻¹ = A := by
    rw [← he, mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')]
  have h₂ := mul_le_mul_of_nonneg_left hh hb.le
  rw [h₁] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hr.le
  have h₄ := congrArg (fun t : ℝ ↦ t * (B * (k : ℝ))) (mul_inv_cancel₀ hr.ne')
  linarith only [h₃, h₄, mul_nonneg (show 0 ≤ (k : ℝ) * B by positivity) (sq_nonneg (r - 1))]

private lemma raw_gap {r A B x y C : ℝ} (hk : 0 < k) (hr : 0 < r) (hb : 0 < B)
    (hc : 0 ≤ C) (he : A * r ^ k = B)
    (hs : 0 < r ^ 2 * (3 * y ^ 2 - C) - (3 * x ^ 2 - C)) :
    C * (B - A) < 3 * k * B * ((r * y - x) * y) := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * r by positivity)
  have hp : 0 < (k : ℝ) * B := by positivity
  linarith only [mul_le_mul_of_nonneg_right (root_gap hr hb he) hc,
    mul_pos hp hs, mul_nonneg hp.le (sq_nonneg (r * y - x))]

noncomputable def slope (k A B : ℕ) := Real.sqrt (ratioSq k A B)

private lemma slope_pow (hk : 0 < k) {A B : ℕ} (ha : 0 < A) :
    (A : ℝ) * slope k A B ^ k = B := by
  apply (pow_left_inj₀ (by unfold slope; positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  unfold slope
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (by unfold ratioSq; positivity)]
  unfold ratioSq
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', mul_div_cancel₀ _ (by positivity)]

theorem raw_lower (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    let A := coef n m k
    let B := coef m n k
    let r := slope k A B
    ((k ^ 2 - 1 : ℕ) : ℝ) * (B - (A : ℝ)) <
      3 * (k : ℝ) * B * ((r * center n k - center m k) * center n k) := by
  intro A B r
  have ha : 0 < A := coef_pos _ _ _
  have hb : 0 < B := coef_pos _ _ _
  apply raw_gap (by omega : 0 < k) (by unfold slope ratioSq; positivity)
    (by positivity) (by positivity) (slope_pow (by omega) ha)
  have hl := (adjusted_approx hk hm he).1
  have hh (z : ℕ) : 3 * (center z k : ℝ) ^ 2 - ↑(k ^ 2 - 1 : ℕ) = (adj z k : ℝ) := by
    have h₀ := congrArg (Nat.cast : ℕ → ℝ) (adj_add z k)
    push_cast at h₀
    linarith only [h₀]
  rw [hh, hh]
  unfold slope
  rw [Real.sq_sqrt (by unfold ratioSq; positivity)]
  exact hl

/-- 下界只含长度、周期系数、分母和正偏移最小公倍数。 -/
theorem slope_lower (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let r := slope k (coef n m k) (coef m n k)
    ((k ^ 2 - 1 : ℕ) : ℝ) <
      ↑(3 * k * coef m n k * offsetLcm k ^ 2 * q ^ (k % 2) * q : ℕ) * (r * q - p) := by
  intro r
  have hb := coef_pos m n k
  have hh := Period.strict (by omega) hm he
  have hz : (0 : ℝ) < (coef m n k : ℝ) - coef n m k := sub_pos.mpr (by exact_mod_cast hh)
  have hw := universal_scale hk hm he hx hy
  have hw' := (Nat.cast_le (α := ℝ)).mpr hw
  push_cast [Nat.cast_sub hh.le] at hw'
  have hp : 0 < r * q - p := by
    apply pos_of_mul_pos_left _ (Nat.cast_nonneg g)
    have hl := (center_approx hk hm he).1
    rw [hx, hy, Nat.cast_mul, Nat.cast_mul] at hl
    rw [sub_mul, mul_assoc]
    exact hl
  have h := raw_lower hk hm he
  rw [hx, hy, Nat.cast_mul, Nat.cast_mul] at h
  apply lt_of_mul_lt_mul_left _ hz.le
  push_cast
  have ht := mul_le_mul_of_nonneg_left hw'
    (show 0 ≤ (3 : ℝ) * k * coef m n k * q * (r * q - p) by positivity)
  unfold r at ht ⊢
  linarith only [ht, h]

/-- 与任何有理上界交叉，得到整数行列式的严格下界。 -/
theorem upper_det (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hb : 0 < b) (hu : coef m n k * b ^ k < coef n m k * a ^ k) :
    (k ^ 2 - 1) * b <
      3 * k * coef m n k * offsetLcm k ^ 2 * q ^ (k % 2) * q * (a * q - b * p) := by
  let r := slope k (coef n m k) (coef m n k)
  have hr : r * b < a := by
    have h₀ : 0 ≤ r := Real.sqrt_nonneg _
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)).mp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (coef n m k : ℝ) by positivity)
    unfold r
    rw [mul_pow, ← mul_assoc, slope_pow (by omega) (coef_pos n m k)]
    exact_mod_cast hu
  let W := 3 * k * coef m n k * offsetLcm k ^ 2 * q ^ (k % 2) * q
  have h₁ : ((k ^ 2 - 1 : ℕ) : ℝ) < W * (r * q - p) := slope_lower hk hm he hx hy
  have h₂ : ((k ^ 2 - 1 : ℕ) : ℝ) * b + (W : ℝ) * (b * (p : ℝ)) < W * (a * (q : ℝ)) := by
    linarith only [mul_lt_mul_of_pos_right h₁ (show 0 < (b : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hr.le (show 0 ≤ (W : ℝ) * q by positivity)]
  have h₃ : (k ^ 2 - 1) * b + W * (b * p) < W * (a * q) := by exact_mod_cast h₂
  rw [Nat.mul_sub]
  exact Nat.lt_sub_of_add_lt h₃

/-- 若端点为相邻渐近分数，右端分母过大将排除左端比例的全部高度。 -/
theorem upper_neighbor (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hb : 0 < b) (hu : coef m n k * b ^ k < coef n m k * a ^ k)
    (hd : q * a = p * b + 1) :
    (k ^ 2 - 1) * b < 3 * k * coef m n k * offsetLcm k ^ 2 * q ^ (k % 2) * q := by
  have h := upper_det hk hm he hx hy hb hu
  rwa [mul_comm a q, hd, mul_comm b p, Nat.add_sub_cancel_left, mul_one] at h

/-- 端点足够分离时，整个原始区间被排除。 -/
theorem Fence.reject_interval (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) p q a b)
    (hs : plainRange k q b (center n k))
    (hbad : 3 * k * coef m n k * offsetLcm k ^ 2 * q ^ (k % 2) * q ≤ (k ^ 2 - 1) * b) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  obtain ⟨_, hx, hy⟩ := h.force_center hk hm he hs
  exact hbad.not_gt (upper_neighbor hk hm he hx hy h.right_pos h.right h.det)

end Erdos677.Ray
