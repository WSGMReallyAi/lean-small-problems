module

public import LeanSmallProblems.Erdos677.Decode

/-!
# 最小起点的幂界与全表真值

把较弱的幂界与全部格子的通过程度合并。高度足够大时，只要周期顺序
和全部格子都满足，连较弱的幂界也已等价于原等式。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Signal Period Readout
open scoped Nat

def limit (k W : ℕ) := (k - 1)! * W * Nat.lcmUpto k

def localPass (m n k : ℕ) :=
  coef n m k < coef m n k ∧ fits m n k (grid k) (coef n m k) (coef m n k)

variable {m n k : ℕ}

theorem necessary (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    localPass m n k ∧ (m + 1) ^ k ≤ limit k (total m n k) :=
  ⟨⟨strict hk hm he,whole Subset.rfl ((exact_ratio m n k).mp he)⟩,
    (pow_le_prodI m k).trans (large_of_eq hk he)⟩

/-- 可用任意局部通过量消除高度上限内的非相等候选。 -/
theorem lift_power {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m)
    (ha : coef n m k < coef m n k)
    (hb : (m + 1) ^ k ≤ limit k (total m n k))
    (hq : coef m n k * Nat.lcmUpto k * (m + k) ^ k ≤
      score m n k S (coef n m k) (coef m n k) * (m + 1) ^ k) :
    lcmInterval m k = lcmInterval n k := by
  apply (exact_ratio m n k).mpr
  apply lift_score hs hk hm ha
  apply Nat.le_of_mul_le_mul_right _ (Nat.lcmUpto_pos k)
  let Q := score m n k S (coef n m k) (coef m n k)
  calc
    _ ≤ coef m n k * (m + k) ^ k * Nat.lcmUpto k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prodI_le_pow _ _))
    _ = coef m n k * Nat.lcmUpto k * (m + k) ^ k := by ring
    _ ≤ Q * (m + 1) ^ k := hq
    _ ≤ Q * limit k (total m n k) := Nat.mul_le_mul_left _ hb
    _ = _ := by unfold limit Q; ring

theorem region_iff {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) (hk : 0 < k) (hm : n + k ≤ m)
    (ht : 2 ^ k * Nat.lcmUpto k * coef m n k ≤ Overlap.mass m n k S) :
    lcmInterval m k = lcmInterval n k ↔
      coef n m k < coef m n k ∧ fits m n k S (coef n m k) (coef m n k) ∧
      (m + 1) ^ k ≤ limit k (Signal.total m n k) := by
  constructor
  · intro he
    have hh := necessary hk hm he
    exact ⟨hh.1.1,whole hs ((exact_ratio m n k).mp he),hh.2⟩
  rintro ⟨ha,hf,hb⟩
  apply lift_power hs hk hm ha hb
  rw [score_full hf]
  calc
    _ ≤ coef m n k * Nat.lcmUpto k * (2 * (m + 1)) ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = 2 ^ k * Nat.lcmUpto k * coef m n k * (m + 1) ^ k := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht

theorem heavy_iff (hk : 0 < k) (hm : n + k ≤ m)
    (ht : 2 ^ k * Nat.lcmUpto k * coef m n k ≤ total m n k) :
    lcmInterval m k = lcmInterval n k ↔
      localPass m n k ∧ (m + 1) ^ k ≤ limit k (total m n k) := by
  rw [region_iff Subset.rfl hk hm ht,localPass,and_assoc]

theorem tall_iff (hk : 0 < k) (hm : n + k ≤ m) (ht : 128 * k ≤ m + 1) :
    lcmInterval m k = lcmInterval n k ↔
      localPass m n k ∧ (m + 1) ^ k ≤ limit k (total m n k) := by
  refine ⟨necessary hk hm,fun h ↦ (heavy_iff hk hm ?_).mpr h⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.factorial_pos (k - 1)) (Nat.lcmUpto_pos k))
  have h₁ := (Nat.factorial_le (Nat.sub_le k 1)).trans (Nat.factorial_le_pow k)
  have h₂ := lcmUpto_le_four_pow k
  have h₃ := (coef_le hk hm).trans h₂
  calc
    _ ≤ (k ^ k * 4 ^ k) * (2 ^ k * 4 ^ k * 4 ^ k) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) h₃)
    _ = (128 * k) ^ k := by simp only [← mul_pow]; ring
    _ ≤ (m + 1) ^ k := Nat.pow_le_pow_left ht _
    _ ≤ limit k (total m n k) := h.2
    _ = _ := by unfold limit; ring

/-- 上轮的严格幂界在高处与不相等精确等价。 -/
theorem strict_iff (hk : 0 < k) (hm : n + k ≤ m) (ht : 128 * k ≤ m + 1)
    (hp : localPass m n k) :
    limit k (total m n k) < (m + 1) ^ k ↔ lcmInterval m k ≠ lcmInterval n k := by
  rw [ne_eq,tall_iff hk hm ht,and_iff_right hp,not_le]

/-- 由任意外部条件选出的最小起点。较弱幂界只要在一个更高候选上成立，
也必在这个起点上成立。 -/
theorem minimum_iff {P : ℕ → Prop} {H W : ℕ}
    (hk : 0 < k) (hm : n + k ≤ H) (ht : 128 * k ≤ H + 1)
    (hp : localPass H n k) (hw : total H n k = W)
    (hH : P H) (hmin : ∀ x, P x → H ≤ x) :
    (∃ x, P x ∧ (x + 1) ^ k ≤ limit k W) ↔ lcmInterval H k = lcmInterval n k := by
  rw [tall_iff hk hm ht,hw,and_iff_right hp]
  constructor
  · rintro ⟨x,hx,hl⟩
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (hmin x hx) 1) k).trans hl
  · exact fun hl ↦ ⟨H,hH,hl⟩

end Erdos677.Height
