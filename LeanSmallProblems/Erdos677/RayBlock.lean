module

public import LeanSmallProblems.Erdos677.RayIndex
public import LeanSmallProblems.Erdos677.RayInvert

/-!
# 只用一张表判断一个分母区间

固定长度、两侧系数和分母区间。借助一对相邻有理数，解出有限张表项。
不需起点的剩余类、中心公因数或高度上限。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {k A B T a b c d m n j : ℕ}

def blockPoint (k A B T a b c d z : ℕ) :=
  let u := entry T a b c d z
  invertedPoint k A B u.1 u.2

def inBlock (k A B T m n : ℕ) : Prop :=
  n + k ≤ m ∧ coef n m k = A ∧ coef m n k = B ∧
    T ≤ denominator m n k ∧ denominator m n k < 2 * T

/-- 所有碰撞都可从所给两分数和一个有界下标恢复，低处同样适用。 -/
theorem block_complete (hk : 3 ≤ k) (h : Neighbors (slope k A B) T a b c d)
    (hb : inBlock k A B T m n) (he : lcmInterval m k = lcmInterval n k) :
    ∃ z < 6 * (k - 1) ^ 2, blockPoint k A B T a b c d z = (m, n) := by
  obtain ⟨hm, rfl, rfl, lo, hi⟩ := hb
  obtain ⟨z, hz, hz'⟩ := center_index hk hm he h lo hi
  have hg := Nat.gcd_pos_of_pos_right (center m k)
    (show 0 < center n k by unfold center; omega)
  refine ⟨z, (Nat.le_mul_of_pos_right z (pow_pos hg 2)).trans_lt hz, ?_⟩
  simp only [blockPoint, hz', direction, denominator]
  exact inverted_point hk hm he (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

def hit (k A B T : ℕ) (w : ℕ × ℕ) : Prop :=
  inBlock k A B T w.1 w.2 ∧ prodI w.1 k * A = prodI w.2 k * B

instance (k A B T : ℕ) (w : ℕ × ℕ) : Decidable (hit k A B T w) := by
  unfold hit inBlock
  infer_instance

/-- 输入的邻分数由外部给定，输出恰是这一分母区间的全部碰撞。 -/
def solutions (k A B T a b c d : ℕ) : Finset (ℕ × ℕ) :=
  ((range (6 * (k - 1) ^ 2)).image (blockPoint k A B T a b c d)).filter (hit k A B T)

theorem solutions_iff (hk : 3 ≤ k) (h : Neighbors (slope k A B) T a b c d) :
    (m, n) ∈ solutions k A B T a b c d ↔
    inBlock k A B T m n ∧ lcmInterval m k = lcmInterval n k := by
  rw [solutions, mem_filter]
  constructor
  · rintro ⟨_, hb, he⟩
    exact ⟨hb, (exact_ratio _ _ _).mpr (by rw [hb.2.1, hb.2.2.1]; exact he)⟩
  · rintro ⟨hb, he⟩
    obtain ⟨z, hz, hh⟩ := block_complete hk h hb he
    refine ⟨mem_image.mpr ⟨z, mem_range.mpr hz, hh⟩, hb, ?_⟩
    have hp := (exact_ratio _ _ _).mp he
    rw [hb.2.1, hb.2.2.1] at hp
    exact hp

/-- 在整段上找失败格，只需对有界下标读出的点作检查。 -/
theorem empty_iff_failure (hk : 3 ≤ k) (h : Neighbors (slope k A B) T a b c d)
    (hj : j + 2 ≤ k) :
    (∀ m n, inBlock k A B T m n → lcmInterval m k ≠ lcmInterval n k) ↔
      ∀ z < 6 * (k - 1) ^ 2, let w := blockPoint k A B T a b c d z
        inBlock k A B T w.1 w.2 → envelope w.1 w.2 k →
          ∃ t ∈ ThinCover.twin k, ¬ ThinTest.atCell w.1 w.2 k t.1 (j + t.2) := by
  constructor
  · intro hn z _ w hb hu
    by_contra! hall
    exact hn _ _ hb ((ThinTest.twin (by omega) hb.1 hu hj).mp hall)
  · intro hf m n hb he
    obtain ⟨z, hz, heq⟩ := block_complete hk h hb he
    have hu := envelope_of_eq (by omega) hb.1 he
    have hw := hf z hz
    rw [heq] at hw
    obtain ⟨t, ht, ht'⟩ := hw hb hu
    exact ht' ((ThinTest.twin (by omega) hb.1 hu hj).mpr he t ht)

end Erdos677.Ray
