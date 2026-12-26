module

public import LeanSmallProblems.Erdos677.RayBracket

/-!
# 两组相邻分数的联合约束

只用整数幂比较核验区间。第一组的左端点一旦确定，所有起点剩余类
共用一个整数尺度。第二组上下端点均对该尺度施加约束。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {m n k a b c d i j l t A B g : ℕ}

def plainRange (k b d y : ℕ) : Prop :=
  3 * (k - 1) ^ 2 * b ≤ y ∧ y < b + d

def squareRange (k j t Y : ℕ) : Prop :=
  60 * (k - 1) ^ 4 * j ≤ Y ∧ Y < j + t

/-- 左端点的比例和尺度只读系数和该端点。 -/
def rootAt (k A B a b : ℕ) := ceilRoot (first a b k A B)

theorem Fence.force_center (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (he : lcmInterval m k = lcmInterval n k) (hs : plainRange k b d (center n k)) :
    let G := rootAt k (coef n m k) (coef m n k) a b
    0 < G ∧ center m k = a * G ∧ center n k = b * G := by
  obtain ⟨u, hu, hx, hy⟩ := (h.center_between (by omega) (coef_pos n m k)).force
    (center_below hk hm he) hs.1 hs.2
  have ht := (Nat.le_mul_of_pos_right _ h.left_pos).trans hs.1
  have hg := (direct hk hm he hx hy ht).2
  simp only [rootAt, hg]
  exact ⟨hu, hx, hy⟩

theorem Fence.force_square (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k ^ 2) (coef m n k ^ 2) i j l t)
    (he : lcmInterval m k = lcmInterval n k) (hs : squareRange k j t (adj n k)) :
    ∃ D, 0 < D ∧ adj m k = i * D ∧ adj n k = j * D :=
  (h.adjusted_between (by omega) (coef_pos n m k)).force
    (adjusted_below hk hm he) hs.1 hs.2

theorem Fence.first_only (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (he : lcmInterval m k = lcmInterval n k) (hs : plainRange k b d (center n k)) :
    highPoint b k (coef n m k) (coef m n k) = (m, n) := by
  obtain ⟨_, hx, hy⟩ := h.force_center hk hm he hs
  have ht := (Nat.le_mul_of_pos_right _ h.left_pos).trans hs.1
  obtain ⟨hp, hg⟩ := direct hk hm he hx hy ht
  simp only [highPoint, hp]
  rw [hg, ← hx, ← hy]
  unfold center
  simp only [Prod.mk.injEq]
  omega

/-- 从左端点的幂比较和分子大于分母，得到奇数长度下的严格正差。 -/
theorem Fence.coefficient_gap (h : Fence k A B a b c d) (hk : 0 < k) (hb : b ≤ a) :
    A * a < B * b := by
  have hh := h.left
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hr, pow_succ', pow_succ', ← mul_assoc, ← mul_assoc] at hh
  by_contra! hu
  exact hh.not_ge (Nat.mul_le_mul hu (Nat.pow_le_pow_left hb r))

/-- 用任意上方有理数估计尺度，分母 t 无需与 b 互素。 -/
theorem scale_lower (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = a * g) (hy : center n k = b * g)
    (ht : 0 < t) (hu : (coef m n k) ^ 2 * t ^ k < (coef n m k) ^ 2 * l ^ k) :
    3 * (a ^ 2 * t) * g ^ 2 + (k ^ 2 - 1) * l <
      3 * (b ^ 2 * l) * g ^ 2 + (k ^ 2 - 1) * t := by
  have hp := past hk (by omega : n < m) (coef_pos n m k) ((exact_ratio m n k).mp he)
  have hlt : adj m k * t < adj n k * l := by
    apply (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp
    rw [mul_pow, mul_pow]
    apply Nat.lt_of_mul_lt_mul_left (a := (coef n m k) ^ 2)
    linarith only [Nat.mul_lt_mul_of_pos_right hp (pow_pos ht k),
      Nat.mul_le_mul_right (adj n k ^ k) hu.le]
  have h₁ := adj_add m k
  have h₂ := adj_add n k
  rw [hx, mul_pow] at h₁
  rw [hy, mul_pow] at h₂
  linarith only [hlt, congrArg (· * t) h₁, congrArg (· * l) h₂]

/-- 两个左端点共同决定尺度平方与修正公因数。 -/
theorem joint_identity (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (h' : Fence k (coef n m k ^ 2) (coef m n k ^ 2) i j l t)
    (hs : plainRange k b d (center n k)) (hs' : squareRange k j t (adj n k)) :
    let R := i * b ^ 2 - j * a ^ 2
    let G := rootAt k (coef n m k) (coef m n k) a b
    0 < R ∧ 3 * R * G ^ 2 = (k ^ 2 - 1) * (i - j) ∧
      ∃ D, 0 < D ∧ D * R = (k ^ 2 - 1) * (a ^ 2 - b ^ 2) ∧
        adj m k = i * D ∧ adj n k = j * D := by
  intro R G
  obtain ⟨hg, hx, hy⟩ := h.force_center hk hm he hs
  obtain ⟨D, hd, hu, hv⟩ := h'.force_square hk hm he hs'
  have hx' := adj_add m k
  have hy' := adj_add n k
  rw [hx, hu, mul_pow] at hx'
  rw [hy, hv, mul_pow] at hy'
  have ha : b < a := Nat.lt_of_mul_lt_mul_right
    (show b * G < a * G by rw [← hx, ← hy]; unfold center; omega)
  have hp := Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0)
  have hc : 0 < k ^ 2 - 1 := Nat.sub_pos_of_lt (by nlinarith)
  have hr : j * a ^ 2 < i * b ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    linarith only [congrArg (· * b ^ 2) hx', congrArg (· * a ^ 2) hy',
      Nat.mul_lt_mul_of_pos_left hp hc]
  have hi : j ≤ i := by
    by_contra! hi
    exact hr.not_ge (Nat.mul_le_mul hi.le hp.le)
  have hr' : R + j * a ^ 2 = i * b ^ 2 := Nat.sub_add_cancel hr.le
  refine ⟨Nat.sub_pos_of_lt hr, ?_, D, hd, ?_, hu, hv⟩
  · unfold G
    linarith only [congrArg ((k ^ 2 - 1) * ·) (Nat.sub_add_cancel hi),
      congrArg (· * j) hx', congrArg (· * i) hy',
      congrArg (· * (3 * rootAt k (coef n m k) (coef m n k) a b ^ 2)) hr']
  · linarith only [congrArg ((k ^ 2 - 1) * ·) (Nat.sub_add_cancel hp.le),
      congrArg (· * b ^ 2) hx', congrArg (· * a ^ 2) hy', congrArg (D * ·) hr']

/-- 联合行列式必须给出完全平方。只含两个下端点和长度。 -/
theorem reject_joint (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : Fence k (coef n m k) (coef m n k) a b c d)
    (h' : Fence k (coef n m k ^ 2) (coef m n k ^ 2) i j l t)
    (hs : plainRange k b d (center n k)) (hs' : squareRange k j t (adj n k))
    (hbad : ¬ IsSquare ((k ^ 2 - 1) * (i - j) / (3 * (i * b ^ 2 - j * a ^ 2)))) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  obtain ⟨hp, hu, _⟩ := joint_identity hk hm he h h' hs hs'
  apply hbad
  rw [← hu, Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) hp)]
  exact ⟨_, pow_two _⟩

end Erdos677.Ray
