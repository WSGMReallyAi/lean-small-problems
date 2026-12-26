module

public import LeanSmallProblems.Erdos677.RayNeighbors
public import LeanSmallProblems.Erdos677.RayLower

/-!
# 分母加倍区间的统一候选表

一对相邻分数覆盖整个区间。给定下标即可用整数运算解出分子分母，
下标范围仅依赖误差界和公因数下界。无需逐个扫描分母。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {r : ℝ} {a b c d T p q g W u v : ℕ}

def width (T b : ℕ) := (T - 1) / b + 1

/-- 第零项为左端点。其余项用正行列式 v 和同一行列式下的位置给出。 -/
def entry (T a b c d z : ℕ) : ℕ × ℕ :=
  if z = 0 then (a, b) else
    let e := width T b
    let v := (z - 1) / e + 1
    let u := (T - 1 + d * v) / b + 1 + (z - 1) % e
    (a * u - c * v, b * u - d * v)

theorem width_band (hb : 0 < b) (ht : 0 < T) (hh : b < 2 * T) :
    T ≤ width T b * b ∧ width T b * b < 2 * T := by
  unfold width
  rw [add_mul, one_mul]
  have hl := Nat.lt_div_mul_add (a := T - 1) hb
  have hu := Nat.div_mul_le_self (T - 1) b
  by_cases h : b < T
  · omega
  rw [Nat.div_eq_of_lt (by omega : T - 1 < b), zero_mul]
  omega

private lemma decode_index (hb : 0 < b) (ht : 0 < T) (hh : b < 2 * T)
    (lo : T ≤ q) (hi : q < 2 * T) (hv : 0 < v)
    (hp : p + c * v = a * u) (hq : q + d * v = b * u) :
    ∃ z, z ≤ v * width T b ∧ entry T a b c d z = (p, q) := by
  let e := width T b
  let s := (T - 1 + d * v) / b + 1
  have he : 0 < e := Nat.succ_pos _
  have hs : s ≤ u := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm u]; omega)
  have ht' : u < s + e := by
    have hl := (width_band hb ht hh).1
    change T ≤ e * b at hl
    have hu : T - 1 + d * v < s * b := by
      unfold s
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hb
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [add_mul, mul_comm u]
    omega
  obtain ⟨i, h⟩ := Nat.exists_eq_add_of_le hs
  have hii : i < e := by omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  refine ⟨i + w * e + 1, ?_, ?_⟩
  · change _ ≤ v * e
    rw [hw, Nat.succ_mul]; omega
  · rw [entry, ite_eq_right (by omega), Nat.add_sub_cancel]
    simp only [← show e = width T b from rfl, Nat.add_mul_div_right _ _ he,
      Nat.div_eq_of_lt hii, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hii, zero_add]
    rw [← show v = w + 1 from hw]
    change (a * (s + i) - c * v, b * (s + i) - d * v) = _
    rw [← h, ← hp, ← hq, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- 整个加倍区间里只有左端点及它左边的方向可能出现。 -/
theorem Neighbors.split (h : Neighbors r T a b c d) (lo : T ≤ q) (hi : q < 2 * T)
    (he : (p : ℝ) < r * q) :
    ∃ u v : ℕ, a * q = b * p + v ∧ p + c * v = a * u ∧ q + d * v = b * u := by
  have ht : 0 < T := by omega
  have hq : (0 : ℝ) < q := by exact_mod_cast (ht.trans_le lo)
  have hd : (0 : ℝ) < d := by exact_mod_cast h.hd
  have h₀ : d * p < c * q := by
    have hh : (d : ℝ) * p < (c : ℝ) * q := by
      linarith only [mul_lt_mul_of_pos_right h.right hq, mul_lt_mul_of_pos_left he hd]
    exact_mod_cast hh
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h₀.le
  have hb : b * p ≤ a * q := by
    by_contra! hp
    have hn := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hp)
    have hm := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h₀)
    linarith only [hn, hm, congrArg (· * q) h.det, h.hs, hi]
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨u, v, hv, ?_, ?_⟩
  · linarith only [congrArg (· * p) h.det, congrArg (· * a) hu, congrArg (· * c) hv]
  · linarith only [congrArg (· * q) h.det, congrArg (· * b) hu, congrArg (· * d) hv]

/-- 以单个非负整数给出全部候选。允许公因数下界随候选变化。 -/
theorem Neighbors.index_twice (h : Neighbors r T a b c d) (lo : T ≤ q) (hi : q < 2 * T)
    (hc : p.Coprime q) (hg : 0 < g) (hw : 0 < W) (hl : 0 < r * ↑(q * g) - ↑(p * g))
    (herr : 2 * ((r * ↑(q * g) - ↑(p * g)) * ↑(q * g)) ≤ W) :
    ∃ z, z * g ^ 2 < W ∧ entry T a b c d z = (p, q) := by
  have ht : 0 < T := by omega
  have he : (p : ℝ) < r * q := by
    have hl := sub_pos.mp hl
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc] at hl
    exact lt_of_mul_lt_mul_right hl (Nat.cast_nonneg _)
  obtain ⟨u, v, hv, hp, hq⟩ := h.split lo hi he
  by_cases hz : v = 0
  · rw [hz, mul_zero, add_zero] at hp hq
    have hu := Nat.dvd_gcd (show u ∣ p by rw [hp]; exact dvd_mul_left _ _)
      (show u ∣ q by rw [hq]; exact dvd_mul_left _ _)
    rw [hc.gcd_eq_one, Nat.dvd_one] at hu
    refine ⟨0, by simp [hw], ?_⟩
    simp [entry, hp, hq, hu]
  obtain ⟨z, hi', hz'⟩ := decode_index h.hb ht h.hbt lo hi (Nat.pos_of_ne_zero hz) hp hq
  have hv' : 2 * v * q * g ^ 2 ≤ b * W := by
    have hv₁ : (a : ℝ) * q = b * (p : ℝ) + v := by exact_mod_cast hv
    rw [Nat.cast_mul, Nat.cast_mul] at herr
    have hh : 2 * (v : ℝ) * q * (g : ℝ) ^ 2 ≤ (b : ℝ) * W := by
      linarith only [congrArg (· * ((q : ℝ) * (g : ℝ) ^ 2)) hv₁,
        mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg b),
        mul_le_mul_of_nonneg_right h.left (show 0 ≤ (q : ℝ) ^ 2 * (g : ℝ) ^ 2 by positivity)]
    exact_mod_cast hh
  have he' := (width_band h.hb ht h.hbt).2
  refine ⟨z, ?_, hz'⟩
  apply Nat.lt_of_mul_lt_mul_right (a := T)
  linarith only [Nat.mul_le_mul_right (g ^ 2 * T) hi',
    Nat.mul_le_mul_left (v * width T b * g ^ 2) lo, Nat.mul_le_mul_left (width T b) hv',
    Nat.mul_lt_mul_of_pos_right he' hw]

theorem Neighbors.index (h : Neighbors r T a b c d) (lo : T ≤ q) (hi : q < 2 * T)
    (hc : p.Coprime q) (hg : 0 < g) (hw : 0 < W) (f : Below r (p * g) (q * g) W) :
    ∃ z, z * g ^ 2 < 2 * W ∧ entry T a b c d z = (p, q) := by
  apply h.index_twice lo hi hc hg (by omega : 0 < 2 * W) f.lower
  push_cast
  have he := f.error
  push_cast at he
  linarith only [he]

variable {m n k A B H : ℕ}

theorem center_index (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (h : Neighbors (slope k (coef n m k) (coef m n k)) T a b c d)
    (lo : T ≤ denominator m n k) (hi : denominator m n k < 2 * T) :
    ∃ z, z * ((center m k).gcd (center n k)) ^ 2 < 6 * (k - 1) ^ 2 ∧
      entry T a b c d z = direction k (m, n) := by
  have hg := Nat.gcd_pos_of_pos_right (center m k)
    (show 0 < center n k by unfold center; omega)
  rw [show 6 * (k - 1) ^ 2 = 2 * (3 * (k - 1) ^ 2) by ring]
  have hw : 0 < k - 1 := by omega
  exact h.index lo hi (Nat.coprime_div_gcd_div_gcd hg) hg (by positivity)
    (by unfold denominator
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
        exact center_below hk hm he)

theorem square_index (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (h : Neighbors (ratioSq k (coef n m k) (coef m n k)) T a b c d)
    (hx : adj m k = p * g) (hy : adj n k = q * g) (hc : p.Coprime q)
    (lo : T ≤ q) (hi : q < 2 * T) :
    ∃ z, z * g ^ 2 < 120 * (k - 1) ^ 4 ∧ entry T a b c d z = (p, q) := by
  have f := adjusted_below hk hm he
  rw [hx, hy] at f
  have hg := Nat.pos_of_mul_pos_left f.pos
  have hw : 0 < k - 1 := by omega
  rw [show 120 * (k - 1) ^ 4 = 2 * (60 * (k - 1) ^ 4) by ring]
  exact h.index lo hi hc hg (by positivity) f

/-- 不要求两段落在给定的周期类。只固定长度和一对实际系数。 -/
theorem indexed_count (hk : 3 ≤ k) (ht : 0 < T) (hH : 0 < H) (S : Finset (ℕ × ℕ))
    (hs : ∀ u ∈ S, u.2 + k ≤ u.1 ∧ lcmInterval u.1 k = lcmInterval u.2 k ∧
      coef u.2 u.1 k = A ∧ coef u.1 u.2 k = B ∧
      H ≤ (center u.1 k).gcd (center u.2 k) ∧
      T ≤ denominator u.1 u.2 k ∧ denominator u.1 u.2 k < 2 * T) :
    S.card ≤ (6 * (k - 1) ^ 2 - 1) / H ^ 2 + 1 := by
  obtain ⟨a, b, c, d, h⟩ := exists_neighbors (show 0 ≤ slope k A B from Real.sqrt_nonneg _) ht
  have hi : Set.InjOn (direction k) (S : Set (ℕ × ℕ)) := by
    intro u hu v hv hd
    obtain ⟨hm, he, h₁, h₂, _⟩ := hs u hu
    obtain ⟨hm', he', h₁', h₂', _⟩ := hs v hv
    exact equal_direction (by omega) hm hm' he he' (by rw [h₁, h₂, h₁', h₂']) hd
  rw [← card_image_iff.mpr hi]
  let U := (6 * (k - 1) ^ 2 - 1) / H ^ 2 + 1
  have hf : S.image (direction k) ⊆ (range U).image (entry T a b c d) := by
    intro w hw
    obtain ⟨⟨m, n⟩, hu, rfl⟩ := mem_image.mp hw
    obtain ⟨hm, he, hA, hB, hg, hl, hr⟩ := hs (m, n) hu
    obtain ⟨z, hz, hz'⟩ := center_index hk hm he (a := a) (b := b) (c := c) (d := d)
      (by rw [hA, hB]; exact h) hl hr
    refine mem_image.mpr ⟨z, mem_range.mpr (Nat.lt_succ_of_le ?_), hz'⟩
    apply (Nat.le_div_iff_mul_le (pow_pos hH 2)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 2)).trans (Nat.le_sub_one_of_lt hz)
  exact (card_le_card hf).trans (card_image_le.trans (card_range U).le)

end Erdos677.Ray
