module

public import LeanSmallProblems.Erdos677.RayConvergent

/-!
# 用任意相邻有理数排除整段高度

目标实数 r 落在 a/b 和 c/d 之间，bc = ad + 1。
N/M 从下方逼近 r，且未约分误差 (rM-N) M 至多 W。
这两条假设覆盖中心和修正平方两种高度。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

/-- 纯整数证书。目标数是 (B/A) 的 1/k 次幂。 -/
structure Fence (k A B a b c d : ℕ) : Prop where
  left_pos : 0 < b
  right_pos : 0 < d
  det : b * c = a * d + 1
  left : A * a ^ k < B * b ^ k
  right : B * d ^ k < A * c ^ k

structure Between (r : ℝ) (a b c d : ℕ) : Prop where
  left_pos : 0 < b
  right_pos : 0 < d
  det : b * c = a * d + 1
  left : (a : ℝ) < r * b
  right : r * d < c

structure Below (r : ℝ) (N M W : ℕ) : Prop where
  pos : 0 < M
  lower : 0 < r * M - N
  error : (r * M - N) * M ≤ W

variable {N M W a b c d k A B : ℕ} {r : ℝ}

theorem Fence.between (h : Fence k A B a b c d) (hk : 0 < k) (ha : 0 < A)
    (hr : 0 ≤ r) (he : (A : ℝ) * r ^ k = B) : Between r a b c d := by
  refine ⟨h.left_pos, h.right_pos, h.det, ?_, ?_⟩
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (A : ℝ) by positivity)
    rw [mul_pow, ← mul_assoc, he]
    exact_mod_cast h.left
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (A : ℝ) by positivity)
    rw [mul_pow, ← mul_assoc, he]
    exact_mod_cast h.right

private theorem Between.upper (h : Between r a b c d) (f : Below r N M W) : d * N < c * M := by
  have hd : (0 : ℝ) < d := by exact_mod_cast h.right_pos
  have hm : (0 : ℝ) < M := by exact_mod_cast f.pos
  have hw : (d : ℝ) * N < (c : ℝ) * M := by
    linarith only [mul_lt_mul_of_pos_right (sub_pos.mp f.lower) hd,
      mul_lt_mul_of_pos_left h.right hm]
  exact_mod_cast hw

/-- 右端点逼近得太好时，直接排除整段 M，无须先给 N 的值。 -/
theorem Between.forbidden (h : Between r a b c d) (f : Below r N M W) :
    b * M < M ^ 2 + W * b * d := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.left_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast h.right_pos
  have hm : (0 : ℝ) < M := by exact_mod_cast f.pos
  have hs : (d : ℝ) * N + 1 ≤ (c : ℝ) * M := by exact_mod_cast h.upper f
  have hx : (b : ℝ) * c = (a : ℝ) * d + 1 := by exact_mod_cast h.det
  have ht : (b : ℝ) * M < (M : ℝ) ^ 2 + W * (b : ℝ) * d := by
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hb hm).le,
      congrArg (fun t ↦ t * (M : ℝ) ^ 2) hx,
      mul_lt_mul_of_pos_right h.left (mul_pos hd (sq_pos_of_pos hm)),
      mul_le_mul_of_nonneg_right f.error (mul_pos hb hd).le]
  exact_mod_cast ht

/-- 左端点左边的有理数，其分母必小于 Wb。 -/
theorem Between.floor (h : Between r a b c d) (f : Below r N M W)
    (hM : W * b ≤ M) : a * M ≤ b * N := by
  by_contra! hn
  have h₀ : (b : ℝ) * N + 1 ≤ (a : ℝ) * M := by exact_mod_cast hn
  have hm : (0 : ℝ) < M := by exact_mod_cast f.pos
  have hu : (W : ℝ) * b ≤ M := by exact_mod_cast hM
  linarith only [mul_lt_mul_of_pos_right h.left (sq_pos_of_pos hm),
    mul_le_mul_of_nonneg_right h₀ hm.le, hu,
    mul_le_mul_of_nonneg_right f.error (Nat.cast_nonneg b)]

/-- 两个非负整数坐标，适用于未约分的高度，且右端点被严格排除。 -/
theorem Between.coordinates (h : Between r a b c d) (f : Below r N M W)
    (hM : W * b ≤ M) :
    ∃ u v : ℕ, 0 < u ∧ N = a * u + c * v ∧ M = b * u + d * v := by
  have h₀ := h.upper f
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h₀.le
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (h.floor f hM)
  refine ⟨u, v, by omega, ?_, ?_⟩
  · linarith only [congrArg (· * N) h.det, congrArg (· * a) hu, congrArg (· * c) hv]
  · linarith only [congrArg (· * M) h.det, congrArg (· * b) hu, congrArg (· * d) hv]

/-- 在左端点之后，两分母之和之前只有左端点的倍数。 -/
theorem Between.force (h : Between r a b c d) (f : Below r N M W)
    (hM : W * b ≤ M) (hs : M < b + d) :
    ∃ u : ℕ, 0 < u ∧ N = a * u ∧ M = b * u := by
  obtain ⟨u, v, hu, hx, hy⟩ := h.coordinates f hM
  have hv : v = 0 := by
    by_contra! hv
    have hi := Nat.le_mul_of_pos_right b hu
    have hj := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hv)
    omega
  exact ⟨u, hu, by simpa [hv] using hx, by simpa [hv] using hy⟩

/-- 取闭区间，只需在两端核对二次不等式。 -/
theorem Between.skip {L H : ℕ} (h : Between r a b c d) (f : Below r N M W)
    (hl : L ^ 2 + W * b * d ≤ b * L) (hh : H ^ 2 + W * b * d ≤ b * H)
    (hm : L ≤ M) (hm' : M ≤ H) : False := by
  rcases le_total (2 * M) b with hu | hu
  · have hv : L + M ≤ b := by omega
    linarith only [h.forbidden f, hl, Nat.mul_le_mul_left (M - L) hv,
      congrArg (· * (L + M)) (Nat.sub_add_cancel hm),
      congrArg (· * b) (Nat.sub_add_cancel hm)]
  · have hv : b ≤ H + M := by omega
    linarith only [h.forbidden f, hh, Nat.mul_le_mul_left (H - M) hv,
      congrArg (· * (H + M)) (Nat.sub_add_cancel hm'),
      congrArg (· * b) (Nat.sub_add_cancel hm')]

variable {m n : ℕ}

private lemma square_root_pow (hk : 0 < k) (ha : 0 < A) (B : ℕ) :
    (A : ℝ) ^ 2 * ratioSq k A B ^ k = (B : ℝ) ^ 2 := by
  unfold ratioSq
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne', mul_div_cancel₀ _ (by positivity)]

theorem Fence.center_between (h : Fence k A B a b c d) (hk : 0 < k) (ha : 0 < A) :
    Between (Real.sqrt (ratioSq k A B)) a b c d := by
  apply h.between hk ha (Real.sqrt_nonneg _)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul,
    Real.sq_sqrt (by unfold ratioSq; positivity), square_root_pow hk ha]

theorem Fence.adjusted_between (h : Fence k (A ^ 2) (B ^ 2) a b c d)
    (hk : 0 < k) (ha : 0 < A) : Between (ratioSq k A B) a b c d := by
  apply h.between hk (pow_pos ha 2) (by unfold ratioSq; positivity)
  push_cast
  exact square_root_pow hk ha B

theorem center_below (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    Below (Real.sqrt (ratioSq k (coef n m k) (coef m n k)))
      (center m k) (center n k) (3 * (k - 1) ^ 2) := by
  obtain ⟨hp, hu⟩ := center_approx hk hm he
  refine ⟨by unfold center; omega, hp, ?_⟩
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  exact hu

theorem adjusted_below (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    Below (ratioSq k (coef n m k) (coef m n k))
      (adj m k) (adj n k) (60 * (k - 1) ^ 4) := by
  obtain ⟨hp, hu⟩ := adjusted_approx hk hm he
  refine ⟨by rw [adj_eq n (by omega)]; positivity, hp, ?_⟩
  push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
  exact hu

end Erdos677.Ray
