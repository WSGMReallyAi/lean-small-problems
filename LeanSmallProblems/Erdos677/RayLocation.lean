module

public import LeanSmallProblems.Erdos677.RayBlock

/-!
# 位置条件下的短表

只要求两个整数比较 3(k−1) ≤ y 和 x ≤ 3y。
外部文献对碰撞的位置估计在这里保持为显式假设。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap Finset

variable {m n k A B T a b c d : ℕ}

def located (m n k : ℕ) : Prop :=
  3 * (k - 1) ≤ center n k ∧ center m k ≤ 3 * center n k

private theorem half_bound {r x y F C : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (hs : x ≤ 3 * y) (hf : 8 * y ^ 2 ≤ 3 * F) (hc : 0 ≤ C) (hp : 0 < r * y - x)
    (h : 3 * (r ^ 2 * y ^ 2 - x ^ 2) * F ≤ 3 * (x ^ 2 - y ^ 2) * C) :
    2 * ((r * y - x) * y) < C := by
  have hx := hy.trans_le hxy
  have hF : 0 < F := by nlinarith only [hf, sq_pos_of_pos hy]
  have h₀ : 3 * (x ^ 2 - y ^ 2) ≤ 8 * x * y := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 3 * x + y by positivity)]
  have h₁ : (x ^ 2 - y ^ 2) * y ≤ x * F := by
    linarith only [mul_le_mul_of_nonneg_right h₀ hy.le, mul_le_mul_of_nonneg_left hf hx.le]
  have h₂ : 2 * ((r * y - x) * x) * F < (x ^ 2 - y ^ 2) * C := by
    linarith only [h, mul_pos (sq_pos_of_pos hp) hF]
  apply lt_of_mul_lt_mul_right _ (mul_pos hx hF).le
  linarith only [mul_lt_mul_of_pos_right h₂ hy, mul_le_mul_of_nonneg_right h₁ hc]

theorem located_error (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hl : located m n k) :
    let r := slope k (coef n m k) (coef m n k)
    2 * ((r * center n k - center m k) * center n k) < ↑(k ^ 2 - 1 : ℕ) := by
  intro r
  obtain ⟨_, hxy, _, h⟩ := chord_real hk hm he
  have hr : r ^ 2 = ratioSq k (coef n m k) (coef m n k) :=
    Real.sq_sqrt (by unfold ratioSq; positivity)
  rw [← hr] at h
  have hc : 1 < k ^ 2 := by nlinarith
  have hs : 3 * ((k : ℝ) - 1) ≤ center n k := by
    have ht : (3 : ℝ) * ↑(k - 1 : ℕ) ≤ center n k := by exact_mod_cast hl.1
    simpa only [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] using ht
  apply half_bound (r := r) (F := 3 * ((center n k : ℝ) ^ 2 - ((k : ℝ) - 1) ^ 2))
    (by exact_mod_cast (show 0 < center n k by unfold center; omega)) hxy
    (by exact_mod_cast hl.2) _ (Nat.cast_nonneg _) (center_approx hk hm he).1
  · push_cast [Nat.cast_sub hc.le]
    linarith only [h]
  · have ht : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 3 * ((k : ℝ) - 1)) hs 2]

theorem located_index (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hl : located m n k)
    (h : Neighbors (slope k (coef n m k) (coef m n k)) T a b c d)
    (lo : T ≤ denominator m n k) (hi : denominator m n k < 2 * T) :
    ∃ z, z * ((center m k).gcd (center n k)) ^ 2 < k ^ 2 - 1 ∧
      entry T a b c d z = direction k (m, n) := by
  have hg := Nat.gcd_pos_of_pos_right (center m k)
    (show 0 < center n k by unfold center; omega)
  have he' := (center_approx hk hm he).1
  have ht := (located_error hk hm he hl).le
  apply h.index_twice lo hi (Nat.coprime_div_gcd_div_gcd hg) hg (Nat.sub_pos_of_lt (by nlinarith))
  all_goals
    unfold denominator
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    first | exact he' | exact ht

/-- 每个符合位置约束的碰撞，都由前 k²−1 个表项中的某一个恢复。 -/
theorem located_complete (hk : 3 ≤ k) (h : Neighbors (slope k A B) T a b c d)
    (hb : inBlock k A B T m n) (he : lcmInterval m k = lcmInterval n k)
    (hl : located m n k) :
    ∃ z < k ^ 2 - 1, blockPoint k A B T a b c d z = (m, n) := by
  obtain ⟨hm, rfl, rfl, lo, hi⟩ := hb
  obtain ⟨z, hz, hz'⟩ := located_index hk hm he hl h lo hi
  have hg := Nat.gcd_pos_of_pos_right (center m k)
    (show 0 < center n k by unfold center; omega)
  refine ⟨z, (Nat.le_mul_of_pos_right z (pow_pos hg 2)).trans_lt hz, ?_⟩
  simp only [blockPoint, hz', direction, denominator]
  exact inverted_point hk hm he (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

/-- 只剩左端点，且对这个分母区间的任意一组合法邻分数均成立。 -/
theorem located_zero (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hl : located m n k)
    (h : Neighbors (slope k (coef n m k) (coef m n k)) T a b c d)
    (lo : T ≤ denominator m n k) (hi : denominator m n k < 2 * T)
    (hg : k ≤ (center m k).gcd (center n k)) :
    direction k (m, n) = (a, b) := by
  obtain ⟨z, hz, hz'⟩ := located_index hk hm he hl h lo hi
  have h₀ : z = 0 := by
    by_contra! hp
    have hh := (Nat.pow_le_pow_left hg 2).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp))
    omega
  simpa [h₀, entry] using hz'.symm

/-- 同一门槛也保证这个比例是渐近分数。 -/
theorem located_convergent (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hl : located m n k)
    (hg : k ≤ (center m k).gcd (center n k)) :
    ∃ j, (center m k : ℚ) / center n k =
      (slope k (coef n m k) (coef m n k)).convergent j := by
  apply convergent_of_gap (by unfold center; omega) (center_approx hk hm he).1
  apply (located_error hk hm he hl).trans_le
  exact_mod_cast (Nat.sub_le (k ^ 2) 1).trans (Nat.pow_le_pow_left hg 2)

end Erdos677.Ray
