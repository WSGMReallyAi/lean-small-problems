module

public import Mathlib

/-!
# Erdős Problem 216：空凸多边形（Horton 集）

设 `g(k)` 为最小的整数，使平面上任意 `g(k)` 个点（无三点共线）中都有一个空凸 `k` 边形，
即 `k` 个处于凸位置的点，其凸包内部不含点集中的点。Erdős 问：`g(k)` 是否存在？

* 来源：<https://www.erdosproblems.com/216>（状态 disproved）。
* 答案：`k ≤ 6` 时存在（`g(3)=3`、`g(4)=5`、Harborth `g(5)=10`、Nicolás/Gerken 证明 `g(6)` 存在、
  Heule–Scheucher `g(6)=30`）；`k ≥ 7` 时不存在（Horton 1983）。
* 形式化陈述：`HasEmptyConvexNGon`、`cardSet` 照抄 google-deepmind/formal-conjectures
  未合并的 PR #6775（`FormalConjectures/ErdosProblems/216.lean`）；该 PR 中 `ConvexIndep` 与
  `NonTrilinear`（`Set.Triplewise`）来自 `FormalConjecturesForMathlib`，这里按其定义逐字展开。
  要求无三点共线是必要的：否则共线点集中没有凸多边形，问题变得平凡。

## 本文件的结果（无 `sorry`、无 `native_decide`）

* `Erdos216.cardSet_eq_empty`：对所有 `n ≥ 7`，`cardSet n = ∅`（即 PR #6775 中的
  `erdos_216.variants.horton`）。
* `Erdos216.erdos_216`：`¬ ∀ k ≥ 3, (cardSet k).Nonempty`，即 PR #6775 中
  `erdos_216 : (∀ k ≥ 3, (cardSet k).Nonempty) ↔ answer(False)` 的内容。

## 证明思路（Horton 集的标准论证：cup/cap 与"高高在上 / 深深在下"，由本项目重新推导后形式化）

* 显式点集：第 `i` 个点为 `(i, f i)`，`f i = ∑_{j<K} bit_j(i) · B^(K-j)`，`B = 4N + 4`。
* 第 `s` 层把下标按模 `2^s` 的余数分组；第 `s` 位把一层分成 `S₀`（该位为 0）和 `S₁`（为 1）。
  不等式估计给出：`S₁` 中任两点的连线严格高于 `S₀` 的所有点（`D_neg_of_S₁`），
  `S₀` 中任两点的连线严格低于 `S₁` 的所有点（`D_pos_of_S₀`）。由此得到一般位置（`D_ne_zero`）。
* `cup`、`cap`：每一层都没有"开"的 4-cup 与 4-cap（对层数下降归纳）。
* `main`：每一层的任意 7 个点中，有三点组成的三角形严格包含该层的某个点。关键是恒等式
  `det(a,b,c) = det(q,b,c) + det(a,q,c) + det(a,b,q)`：三项同号时 `q` 在三角形 `abc` 的严格内部。
* 几何桥接：三角形严格内部的点属于 `interior (convexHull ℝ X)`，与"空"的条件矛盾。
-/

@[expose] public section

open Finset

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos216

noncomputable section


/-! ## An explicit Horton set

The `i`-th point is `(i, f i)` with `f i = ∑_{j < K} bit_j(i) · B^(K-j)` and `B = 4N + 4`.
Level `s` groups the indices by their residue mod `2^s`; the next bit splits a level into
`S₀` (bit `0`) and `S₁` (bit `1`), and the weight of that bit dominates all lower weights. -/

/-- The base of the vertical scale. -/
def B (N : ℕ) : ℝ := 4 * N + 4

/-- The contribution of bit `j` of `i`. -/
def t (N K i j : ℕ) : ℝ := if i.testBit j then B N ^ (K - j) else 0

/-- The height of the `i`-th point. -/
def f (N K i : ℕ) : ℝ := ∑ j ∈ range K, t N K i j

/-- The orientation determinant of the points with indices `a, b, c`; for `a < b` it is
positive iff the point `c` lies strictly above the line through the points `a` and `b`. -/
def D (N K a b c : ℕ) : ℝ :=
  ((b : ℝ) - a) * (f N K c - f N K a) - (f N K b - f N K a) * ((c : ℝ) - a)

/-- The indices `< N` that are `≡ r (mod 2^s)`. -/
def S (N r s : ℕ) : Finset ℕ := (range N).filter (fun i => i % 2 ^ s = r)

variable {N K : ℕ}

lemma four_le_B : (4 : ℝ) ≤ B N := by unfold B; have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith

lemma B_pos : (0 : ℝ) < B N := by have := four_le_B (N := N); linarith

lemma t_nonneg (i j : ℕ) : 0 ≤ t N K i j := by
  unfold t; split_ifs
  · exact pow_nonneg B_pos.le _
  · exact le_rfl

lemma t_le (i j : ℕ) : t N K i j ≤ B N ^ (K - j) := by
  unfold t; split_ifs
  · exact le_rfl
  · exact pow_nonneg B_pos.le _

/-- The weights above level `s` add up to at most twice the weight at level `s`. -/
lemma sum_Ico_pow_le (s : ℕ) : ∑ j ∈ Ico s K, B N ^ (K - j) ≤ 2 * B N ^ (K - s) := by
  induction h : K - s generalizing s with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega)]
    simp only [sum_empty, pow_zero]
    norm_num
  | succ d ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 := ih (s + 1) (by omega)
    rw [h, pow_succ]
    have hd : 0 ≤ B N ^ d := pow_nonneg B_pos.le _
    have := four_le_B (N := N)
    nlinarith

/-- Splitting the height at level `s`. -/
lemma f_split {s : ℕ} (hs : s < K) (i : ℕ) :
    f N K i = (∑ j ∈ range s, t N K i j) + t N K i s + ∑ j ∈ Ico (s + 1) K, t N K i j := by
  unfold f
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le s) hs.le,
    Finset.sum_eq_sum_Ico_succ_bot hs, ← Finset.range_eq_Ico]
  ring

lemma low_eq {s r i : ℕ} (h : i % 2 ^ s = r) :
    ∑ j ∈ range s, t N K i j = ∑ j ∈ range s, t N K r j := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < s := Finset.mem_range.1 hj
  have : r.testBit j = i.testBit j := by
    rw [← h, Nat.testBit_mod_two_pow]; simp [hj']
  simp [t, this]

lemma high_nonneg (s i : ℕ) : 0 ≤ ∑ j ∈ Ico (s + 1) K, t N K i j :=
  Finset.sum_nonneg fun j _ => t_nonneg i j

lemma high_le (s i : ℕ) :
    ∑ j ∈ Ico (s + 1) K, t N K i j ≤ 2 * B N ^ (K - s - 1) := by
  calc ∑ j ∈ Ico (s + 1) K, t N K i j ≤ ∑ j ∈ Ico (s + 1) K, B N ^ (K - j) :=
        Finset.sum_le_sum fun j _ => t_le i j
    _ ≤ 2 * B N ^ (K - (s + 1)) := sum_Ico_pow_le (s + 1)
    _ = 2 * B N ^ (K - s - 1) := by rw [Nat.sub_sub]

lemma testBit_of_S₀ {r s i : ℕ} (hr : r < 2 ^ s) (h : i % 2 ^ (s + 1) = r) :
    i.testBit s = false := by
  have : (i % 2 ^ (s + 1)).testBit s = i.testBit s := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← this, h]
  exact Nat.testBit_eq_false_of_lt hr

lemma testBit_of_S₁ {r s i : ℕ} (hr : r < 2 ^ s) (h : i % 2 ^ (s + 1) = r + 2 ^ s) :
    i.testBit s = true := by
  have : (i % 2 ^ (s + 1)).testBit s = i.testBit s := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← this, h, add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr]
  rfl

lemma mod_of_mod_succ {r s i : ℕ} (hr : r < 2 ^ s) (h : i % 2 ^ (s + 1) = r) : i % 2 ^ s = r := by
  have : i % 2 ^ (s + 1) % 2 ^ s = i % 2 ^ s :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ s))
  rw [← this, h, Nat.mod_eq_of_lt hr]

lemma mod_of_mod_succ' {r s i : ℕ} (hr : r < 2 ^ s) (h : i % 2 ^ (s + 1) = r + 2 ^ s) :
    i % 2 ^ s = r := by
  have : i % 2 ^ (s + 1) % 2 ^ s = i % 2 ^ s :=
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ s))
  rw [← this, h, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- The common shape of the heights at level `s`: a part shared by the whole level, the bit
`s` term, and a small remainder. -/
lemma f_shape {s r i : ℕ} (hs : s < K) (hi : i % 2 ^ s = r) :
    ∃ h, 0 ≤ h ∧ h ≤ 2 * B N ^ (K - s - 1) ∧
      f N K i = (∑ j ∈ range s, t N K r j) + t N K i s + h :=
  ⟨_, high_nonneg s i, high_le s i, by rw [f_split hs, low_eq hi]⟩

lemma B_pow_succ {s : ℕ} (hs : s < K) : B N ^ (K - s) = B N * B N ^ (K - s - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- **High above.** A line through two points of `S₁` passes strictly above every point of `S₀`. -/
theorem D_neg_of_S₁ {s r a b c : ℕ} (hs : s < K) (hr : r < 2 ^ s)
    (ha : a ∈ S N (r + 2 ^ s) (s + 1)) (hb : b ∈ S N (r + 2 ^ s) (s + 1)) (hab : a < b)
    (hc : c ∈ S N r (s + 1)) : D N K a b c < 0 := by
  simp only [S, mem_filter, mem_range] at ha hb hc
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  obtain ⟨hc', hc⟩ := hc
  obtain ⟨xa, xa0, xa1, fa⟩ := f_shape (N := N) hs (mod_of_mod_succ' hr ha)
  obtain ⟨xb, xb0, xb1, fb⟩ := f_shape (N := N) hs (mod_of_mod_succ' hr hb)
  obtain ⟨xc, xc0, xc1, fc⟩ := f_shape (N := N) hs (mod_of_mod_succ hr hc)
  have ta : t N K a s = B N ^ (K - s) := by simp [t, testBit_of_S₁ hr ha]
  have tb : t N K b s = B N ^ (K - s) := by simp [t, testBit_of_S₁ hr hb]
  have tc : t N K c s = 0 := by simp [t, testBit_of_S₀ hr hc]
  rw [ta] at fa; rw [tb] at fb; rw [tc] at fc
  set X := B N ^ (K - s - 1) with hX
  have hX0 : 0 < X := pow_pos B_pos _
  have hE : B N ^ (K - s) = B N * X := B_pow_succ hs
  rw [hE] at fa fb
  have hB := four_le_B (N := N)
  have hBN : B N = 4 * N + 4 := rfl
  have hab' : (1 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hca1 : (c : ℝ) - a ≤ N := by
    have : (c : ℝ) < N := by exact_mod_cast hc'
    have : (0 : ℝ) ≤ a := a.cast_nonneg
    linarith
  have hca2 : -(N : ℝ) ≤ (c : ℝ) - a := by
    have : (a : ℝ) < N := by exact_mod_cast ha'
    have : (0 : ℝ) ≤ c := c.cast_nonneg
    linarith
  unfold D
  rw [fa, fb, fc]
  -- first term: `(b - a) * (xc - xa - B X) ≤ xc - xa - B X < 0`
  have h1 : xc - xa - B N * X < 0 := by nlinarith
  have t1 : ((b : ℝ) - a) * (xc - xa - B N * X) ≤ xc - xa - B N * X := by nlinarith
  -- second term: `|(xb - xa) * (c - a)| ≤ 2 X N`
  have t2 : -(2 * X * N) ≤ (xb - xa) * ((c : ℝ) - a) := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * X - (xb - xa) by linarith)
        (show 0 ≤ (N : ℝ) - ((c : ℝ) - a) by linarith),
      mul_nonneg (show 0 ≤ 2 * X + (xb - xa) by linarith)
        (show 0 ≤ (N : ℝ) + ((c : ℝ) - a) by linarith)]
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have : ((b : ℝ) - a) * (((∑ j ∈ range s, t N K r j) + 0 + xc) -
      ((∑ j ∈ range s, t N K r j) + B N * X + xa)) -
      (((∑ j ∈ range s, t N K r j) + B N * X + xb) -
      ((∑ j ∈ range s, t N K r j) + B N * X + xa)) * ((c : ℝ) - a) =
      ((b : ℝ) - a) * (xc - xa - B N * X) - (xb - xa) * ((c : ℝ) - a) := by ring
  rw [this]
  nlinarith

/-- **Deep below.** A line through two points of `S₀` passes strictly below every point of `S₁`. -/
theorem D_pos_of_S₀ {s r a b c : ℕ} (hs : s < K) (hr : r < 2 ^ s)
    (ha : a ∈ S N r (s + 1)) (hb : b ∈ S N r (s + 1)) (hab : a < b)
    (hc : c ∈ S N (r + 2 ^ s) (s + 1)) : 0 < D N K a b c := by
  simp only [S, mem_filter, mem_range] at ha hb hc
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  obtain ⟨hc', hc⟩ := hc
  obtain ⟨xa, xa0, xa1, fa⟩ := f_shape (N := N) hs (mod_of_mod_succ hr ha)
  obtain ⟨xb, xb0, xb1, fb⟩ := f_shape (N := N) hs (mod_of_mod_succ hr hb)
  obtain ⟨xc, xc0, xc1, fc⟩ := f_shape (N := N) hs (mod_of_mod_succ' hr hc)
  have ta : t N K a s = 0 := by simp [t, testBit_of_S₀ hr ha]
  have tb : t N K b s = 0 := by simp [t, testBit_of_S₀ hr hb]
  have tc : t N K c s = B N ^ (K - s) := by simp [t, testBit_of_S₁ hr hc]
  rw [ta] at fa; rw [tb] at fb; rw [tc] at fc
  set X := B N ^ (K - s - 1) with hX
  have hX0 : 0 < X := pow_pos B_pos _
  have hE : B N ^ (K - s) = B N * X := B_pow_succ hs
  rw [hE] at fc
  have hB := four_le_B (N := N)
  have hBN : B N = 4 * N + 4 := rfl
  have hab' : (1 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    linarith
  have hca1 : (c : ℝ) - a ≤ N := by
    have : (c : ℝ) < N := by exact_mod_cast hc'
    have : (0 : ℝ) ≤ a := a.cast_nonneg
    linarith
  have hca2 : -(N : ℝ) ≤ (c : ℝ) - a := by
    have : (a : ℝ) < N := by exact_mod_cast ha'
    have : (0 : ℝ) ≤ c := c.cast_nonneg
    linarith
  unfold D
  rw [fa, fb, fc]
  have h1 : 0 < xc - xa + B N * X := by nlinarith
  have t1 : xc - xa + B N * X ≤ ((b : ℝ) - a) * (xc - xa + B N * X) := by nlinarith
  have t2 : (xb - xa) * ((c : ℝ) - a) ≤ 2 * X * N := by
    nlinarith [mul_nonneg (show 0 ≤ 2 * X - (xb - xa) by linarith)
        (show 0 ≤ (N : ℝ) + ((c : ℝ) - a) by linarith),
      mul_nonneg (show 0 ≤ 2 * X + (xb - xa) by linarith)
        (show 0 ≤ (N : ℝ) - ((c : ℝ) - a) by linarith)]
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have : ((b : ℝ) - a) * (((∑ j ∈ range s, t N K r j) + B N * X + xc) -
      ((∑ j ∈ range s, t N K r j) + 0 + xa)) -
      (((∑ j ∈ range s, t N K r j) + 0 + xb) -
      ((∑ j ∈ range s, t N K r j) + 0 + xa)) * ((c : ℝ) - a) =
      ((b : ℝ) - a) * (xc - xa + B N * X) - (xb - xa) * ((c : ℝ) - a) := by ring
  rw [this]
  nlinarith

/-! ## Algebra of the determinant -/

lemma D_swap12 (a b c : ℕ) : D N K b a c = - D N K a b c := by unfold D; ring
lemma D_swap23 (a b c : ℕ) : D N K a c b = - D N K a b c := by unfold D; ring
lemma D_cycle (a b c : ℕ) : D N K b c a = D N K a b c := by unfold D; ring

/-- The key identity: `det(a,b,c) = det(q,b,c) + det(a,q,c) + det(a,b,q)`. -/
lemma D_decomp (a b c q : ℕ) : D N K a b c = D N K q b c + D N K a q c + D N K a b q := by
  unfold D; ring

/-! ## Combinatorics of the levels -/

lemma S_succ_sub {r s : ℕ} (hr : r < 2 ^ s) : S N r (s + 1) ⊆ S N r s := by
  intro i hi
  simp only [S, mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1, mod_of_mod_succ hr hi.2⟩

lemma S_succ_sub' {r s : ℕ} (hr : r < 2 ^ s) : S N (r + 2 ^ s) (s + 1) ⊆ S N r s := by
  intro i hi
  simp only [S, mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1, mod_of_mod_succ' hr hi.2⟩

lemma mem_S_split {r s i : ℕ} (hi : i ∈ S N r s) :
    i ∈ S N r (s + 1) ∨ i ∈ S N (r + 2 ^ s) (s + 1) := by
  simp only [S, mem_filter, mem_range] at hi ⊢
  obtain ⟨hi1, hi2⟩ := hi
  rw [Nat.mod_pow_succ, hi2]
  have : i / 2 ^ s % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : i / 2 ^ s % 2
  · left; exact ⟨hi1, by ring⟩
  · right; exact ⟨hi1, by ring⟩

lemma not_mem_both {r s i : ℕ} (h0 : i ∈ S N r (s + 1)) (h1 : i ∈ S N (r + 2 ^ s) (s + 1)) :
    False := by
  simp only [S, mem_filter] at h0 h1
  have := h0.2.symm.trans h1.2
  have : 0 < 2 ^ s := Nat.two_pow_pos s
  omega

lemma S_base (hN : N ≤ 2 ^ K) {r i j : ℕ} (hi : i ∈ S N r K) (hj : j ∈ S N r K) : i = j := by
  simp only [S, mem_filter, mem_range] at hi hj
  rw [Nat.mod_eq_of_lt (by omega)] at hi hj
  omega

lemma step_mod {a M : ℕ} {r : ℕ} (ha : a % M = r) {b : ℕ} (hb : b % M = r) (hab : a < b)
    (_hM : 0 < M) : a + M ≤ b := by
  have h1 : (b - a) % M = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hb.trans ha.symm)
  have h2 : M ≤ b - a := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
  omega

/-- Between two points of `S₀` there is a point of `S₁`. -/
lemma between₀ {r s a b : ℕ} (hr : r < 2 ^ s) (ha : a ∈ S N r (s + 1)) (hb : b ∈ S N r (s + 1))
    (hab : a < b) : a + 2 ^ s ∈ S N (r + 2 ^ s) (s + 1) ∧ a < a + 2 ^ s ∧ a + 2 ^ s < b := by
  simp only [S, mem_filter, mem_range] at ha hb ⊢
  have hp : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have h := step_mod ha.2 hb.2 hab (by omega)
  refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
  rw [Nat.add_mod, ha.2, Nat.mod_eq_of_lt (show 2 ^ s < 2 ^ (s + 1) by omega),
    Nat.mod_eq_of_lt (show r + 2 ^ s < 2 ^ (s + 1) by omega)]

/-- Between two points of `S₁` there is a point of `S₀`. -/
lemma between₁ {r s a b : ℕ} (hr : r < 2 ^ s) (ha : a ∈ S N (r + 2 ^ s) (s + 1))
    (hb : b ∈ S N (r + 2 ^ s) (s + 1)) (hab : a < b) :
    a + 2 ^ s ∈ S N r (s + 1) ∧ a < a + 2 ^ s ∧ a + 2 ^ s < b := by
  simp only [S, mem_filter, mem_range] at ha hb ⊢
  have hp : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  have h := step_mod ha.2 hb.2 hab (by omega)
  refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
  rw [Nat.add_mod, ha.2, Nat.mod_eq_of_lt (show 2 ^ s < 2 ^ (s + 1) by omega),
    show r + 2 ^ s + 2 ^ s = r + 2 ^ (s + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (show r < 2 ^ (s + 1) by omega)]

/-! ## General position -/

lemma ne_zero_of_S₁S₁S₀ {s r x y z : ℕ} (hs : s < K) (hr : r < 2 ^ s)
    (hx : x ∈ S N (r + 2 ^ s) (s + 1)) (hy : y ∈ S N (r + 2 ^ s) (s + 1)) (hxy : x ≠ y)
    (hz : z ∈ S N r (s + 1)) : D N K x y z ≠ 0 := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (D_neg_of_S₁ hs hr hx hy h hz).ne
  · rw [← neg_neg (D N K x y z), ← D_swap12]
    exact neg_ne_zero.2 (D_neg_of_S₁ hs hr hy hx h hz).ne

lemma ne_zero_of_S₀S₀S₁ {s r x y z : ℕ} (hs : s < K) (hr : r < 2 ^ s)
    (hx : x ∈ S N r (s + 1)) (hy : y ∈ S N r (s + 1)) (hxy : x ≠ y)
    (hz : z ∈ S N (r + 2 ^ s) (s + 1)) : D N K x y z ≠ 0 := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (D_pos_of_S₀ hs hr hx hy h hz).ne'
  · rw [← neg_neg (D N K x y z), ← D_swap12]
    exact neg_ne_zero.2 (D_pos_of_S₀ hs hr hy hx h hz).ne'

/-- Any three distinct points of the Horton set are in general position. -/
theorem D_ne_zero (hN : N ≤ 2 ^ K) : ∀ d ≤ K, ∀ r < 2 ^ (K - d), ∀ a ∈ S N r (K - d),
    ∀ b ∈ S N r (K - d), ∀ c ∈ S N r (K - d), a ≠ b → b ≠ c → a ≠ c → D N K a b c ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro _ r _ a ha b hb c hc hab _ _
    exact absurd (S_base hN (by simpa using ha) (by simpa using hb)) hab
  | succ d ih =>
    intro hd r hr a ha b hb c hc hab hbc hac
    set s := K - (d + 1) with hs_def
    have hs : s < K := by omega
    have hsd : K - d = s + 1 := by omega
    have hr' : r + 2 ^ s < 2 ^ (K - d) := by rw [hsd, pow_succ]; omega
    have hr0 : r < 2 ^ (K - d) := by omega
    have ih0 := ih (by omega) r hr0
    have ih1 := ih (by omega) (r + 2 ^ s) hr'
    rw [hsd] at ih0 ih1
    rcases mem_S_split ha with ha0 | ha1 <;> rcases mem_S_split hb with hb0 | hb1 <;>
      rcases mem_S_split hc with hc0 | hc1
    · exact ih0 a ha0 b hb0 c hc0 hab hbc hac
    · exact ne_zero_of_S₀S₀S₁ hs hr ha0 hb0 hab hc1
    · rw [← neg_neg (D N K a b c), ← D_swap23]
      exact neg_ne_zero.2 (ne_zero_of_S₀S₀S₁ hs hr ha0 hc0 hac hb1)
    · rw [← D_cycle]
      exact ne_zero_of_S₁S₁S₀ hs hr hb1 hc1 hbc ha0
    · rw [← D_cycle]
      exact ne_zero_of_S₀S₀S₁ hs hr hb0 hc0 hbc ha1
    · rw [← neg_neg (D N K a b c), ← D_swap23]
      exact neg_ne_zero.2 (ne_zero_of_S₁S₁S₀ hs hr ha1 hc1 hac hb0)
    · exact ne_zero_of_S₁S₁S₀ hs hr ha1 hb1 hab hc0
    · exact ih1 a ha1 b hb1 c hc1 hab hbc hac

/-! ## No open 4-cups and no open 4-caps -/

set_option synthInstance.maxHeartbeats 400000 in
-- `decide` has to find a `Decidable` instance for a statement quantified over all colourings
-- `Fin 4 → Bool` with nested implications; the default instance-search budget is too small.
set_option synthInstance.maxSize 2000 in
/-- The finite combinatorial core of `cup` and `cap`. Colour four points (in order) `true` or
`false`. If (1) a `false` point never lies outside two `true` points and (2) a `true` point never
lies between two `false` points, then either all points are `true` or two consecutive points are
`false`. Checked by `decide` over all 16 colourings. -/
lemma comb4 (t : Fin 4 → Bool)
    (h1 : ∀ i j l : Fin 4, i < j → (l < i ∨ j < l) → t i = true → t j = true → t l = false → False)
    (h2 : ∀ a m b : Fin 4, a < m → m < b → t a = false → t b = false → t m = true → False) :
    (∀ i, t i = true) ∨ ∃ i : Fin 3, t i.castSucc = false ∧ t i.succ = false := by
  revert t h1 h2
  decide

/-- In a level there is no "open" 4-cup: for any four points forming a cup, some point of the
level lies strictly above the segment between two consecutive points of the cup. -/
theorem cup (hN : N ≤ 2 ^ K) : ∀ d ≤ K, ∀ r < 2 ^ (K - d), ∀ c : Fin 4 → ℕ, StrictMono c →
    (∀ i, c i ∈ S N r (K - d)) → (∀ i j k, i < j → j < k → 0 < D N K (c i) (c j) (c k)) →
    ∃ i : Fin 3, ∃ p ∈ S N r (K - d), c i.castSucc < p ∧ p < c i.succ ∧
      0 < D N K (c i.castSucc) (c i.succ) p := by
  intro d
  induction d with
  | zero =>
    intro _ r _ c hc hcS _
    exact absurd (S_base hN (by simpa using hcS 0) (by simpa using hcS 1))
      (hc (show (0 : Fin 4) < 1 by decide)).ne
  | succ d ih =>
    intro hd r hr c hc hcS hcup
    set s := K - (d + 1) with hs_def
    have hs : s < K := by omega
    have hsd : K - d = s + 1 := by omega
    have hr' : r + 2 ^ s < 2 ^ (K - d) := by rw [hsd, pow_succ]; omega
    by_cases hall : ∀ i, c i ∈ S N (r + 2 ^ s) (s + 1)
    · obtain ⟨i, p, hp, h⟩ := ih (by omega) (r + 2 ^ s) hr' c hc (by rw [hsd]; exact hall) hcup
      rw [hsd] at hp
      exact ⟨i, p, S_succ_sub' hr hp, h⟩
    · have key := comb4 (fun i => decide (c i ∈ S N (r + 2 ^ s) (s + 1)))
        (by
          intro i j l hij hl ti tj tl
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ti tj tl
          have hl0 : c l ∈ S N r (s + 1) := (mem_S_split (hcS l)).resolve_right tl
          have hneg := D_neg_of_S₁ hs hr ti tj (hc hij) hl0
          rcases hl with hl | hl
          · have := hcup l i j hl hij
            rw [← D_cycle] at this
            linarith
          · have := hcup i j l hij hl
            linarith)
        (by
          intro a m b ham hmb ta tb tm
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ta tb tm
          have ha0 : c a ∈ S N r (s + 1) := (mem_S_split (hcS a)).resolve_right ta
          have hb0 : c b ∈ S N r (s + 1) := (mem_S_split (hcS b)).resolve_right tb
          have hpos := D_pos_of_S₀ hs hr ha0 hb0 (hc (ham.trans hmb)) tm
          have := hcup a m b ham hmb
          rw [← neg_neg (D N K (c a) (c m) (c b)), D_swap23] at this
          linarith)
      rcases key with key | ⟨i, hi0, hi1⟩
      · exact absurd (fun i => by simpa using key i) hall
      · simp only [decide_eq_false_iff_not] at hi0 hi1
        have h0 : c i.castSucc ∈ S N r (s + 1) := (mem_S_split (hcS _)).resolve_right hi0
        have h1 : c i.succ ∈ S N r (s + 1) := (mem_S_split (hcS _)).resolve_right hi1
        have hlt : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
        obtain ⟨hp, hp1, hp2⟩ := between₀ hr h0 h1 hlt
        exact ⟨i, _, S_succ_sub' hr hp, hp1, hp2, D_pos_of_S₀ hs hr h0 h1 hlt hp⟩

/-- In a level there is no "open" 4-cap. -/
theorem cap (hN : N ≤ 2 ^ K) : ∀ d ≤ K, ∀ r < 2 ^ (K - d), ∀ c : Fin 4 → ℕ, StrictMono c →
    (∀ i, c i ∈ S N r (K - d)) → (∀ i j k, i < j → j < k → D N K (c i) (c j) (c k) < 0) →
    ∃ i : Fin 3, ∃ p ∈ S N r (K - d), c i.castSucc < p ∧ p < c i.succ ∧
      D N K (c i.castSucc) (c i.succ) p < 0 := by
  intro d
  induction d with
  | zero =>
    intro _ r _ c hc hcS _
    exact absurd (S_base hN (by simpa using hcS 0) (by simpa using hcS 1))
      (hc (show (0 : Fin 4) < 1 by decide)).ne
  | succ d ih =>
    intro hd r hr c hc hcS hcap
    set s := K - (d + 1) with hs_def
    have hs : s < K := by omega
    have hsd : K - d = s + 1 := by omega
    have hr0 : r < 2 ^ (K - d) := by rw [hsd, pow_succ]; omega
    by_cases hall : ∀ i, c i ∈ S N r (s + 1)
    · obtain ⟨i, p, hp, h⟩ := ih (by omega) r hr0 c hc (by rw [hsd]; exact hall) hcap
      rw [hsd] at hp
      exact ⟨i, p, S_succ_sub hr hp, h⟩
    · have key := comb4 (fun i => decide (c i ∈ S N r (s + 1)))
        (by
          intro i j l hij hl ti tj tl
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ti tj tl
          have hl1 : c l ∈ S N (r + 2 ^ s) (s + 1) := (mem_S_split (hcS l)).resolve_left tl
          have hpos := D_pos_of_S₀ hs hr ti tj (hc hij) hl1
          rcases hl with hl | hl
          · have := hcap l i j hl hij
            rw [← D_cycle] at this
            linarith
          · have := hcap i j l hij hl
            linarith)
        (by
          intro a m b ham hmb ta tb tm
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ta tb tm
          have ha1 : c a ∈ S N (r + 2 ^ s) (s + 1) := (mem_S_split (hcS a)).resolve_left ta
          have hb1 : c b ∈ S N (r + 2 ^ s) (s + 1) := (mem_S_split (hcS b)).resolve_left tb
          have hneg := D_neg_of_S₁ hs hr ha1 hb1 (hc (ham.trans hmb)) tm
          have := hcap a m b ham hmb
          rw [← neg_neg (D N K (c a) (c m) (c b)), D_swap23] at this
          linarith)
      rcases key with key | ⟨i, hi0, hi1⟩
      · exact absurd (fun i => by simpa using key i) hall
      · simp only [decide_eq_false_iff_not] at hi0 hi1
        have h0 : c i.castSucc ∈ S N (r + 2 ^ s) (s + 1) :=
          (mem_S_split (hcS _)).resolve_left hi0
        have h1 : c i.succ ∈ S N (r + 2 ^ s) (s + 1) := (mem_S_split (hcS _)).resolve_left hi1
        have hlt : c i.castSucc < c i.succ := hc Fin.castSucc_lt_succ
        obtain ⟨hp, hp1, hp2⟩ := between₁ hr h0 h1 hlt
        exact ⟨i, _, S_succ_sub hr hp, hp1, hp2, D_neg_of_S₁ hs hr h0 h1 hlt hp⟩

/-! ## No 7-holes -/

/-- The point with index `q` lies strictly inside the triangle with vertices `a, b, c`. -/
def Inside (N K a b c q : ℕ) : Prop :=
  (0 < D N K q b c ∧ 0 < D N K a q c ∧ 0 < D N K a b q) ∨
    (D N K q b c < 0 ∧ D N K a q c < 0 ∧ D N K a b q < 0)

/-- **Horton.** Among any seven points of a level there are three whose triangle contains,
strictly inside, a point of the level. -/
theorem main (hN : N ≤ 2 ^ K) : ∀ d ≤ K, ∀ r < 2 ^ (K - d), ∀ X : Finset ℕ,
    X ⊆ S N r (K - d) → 7 ≤ X.card →
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ q ∈ S N r (K - d), Inside N K a b c q := by
  intro d
  induction d with
  | zero =>
    intro _ r _ X hX h7
    have : X.card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
      S_base hN (by simpa using hX hi) (by simpa using hX hj)
    omega
  | succ d ih =>
    intro hd r hr X hX h7
    set s := K - (d + 1) with hs_def
    have hs : s < K := by omega
    have hsd : K - d = s + 1 := by omega
    have hr' : r + 2 ^ s < 2 ^ (K - d) := by rw [hsd, pow_succ]; omega
    have hr0 : r < 2 ^ (K - d) := by omega
    have gp := D_ne_zero hN (d + 1) hd r hr
    set X₀ := X.filter (· ∈ S N r (s + 1)) with hX₀
    set X₁ := X.filter (· ∈ S N (r + 2 ^ s) (s + 1)) with hX₁
    have hX₀S : ∀ i ∈ X₀, i ∈ S N r (s + 1) := fun i hi => (mem_filter.1 hi).2
    have hX₁S : ∀ i ∈ X₁, i ∈ S N (r + 2 ^ s) (s + 1) := fun i hi => (mem_filter.1 hi).2
    have hX₀X : ∀ i ∈ X₀, i ∈ X := fun i hi => (mem_filter.1 hi).1
    have hX₁X : ∀ i ∈ X₁, i ∈ X := fun i hi => (mem_filter.1 hi).1
    have hcard : X₀.card + X₁.card = X.card := by
      have : X₁ = X.filter (fun i => ¬ i ∈ S N r (s + 1)) := by
        ext i
        simp only [X₁, mem_filter]
        constructor
        · rintro ⟨hi, h1⟩; exact ⟨hi, fun h0 => not_mem_both h0 h1⟩
        · rintro ⟨hi, h0⟩; exact ⟨hi, (mem_S_split (hX hi)).resolve_left h0⟩
      rw [this]
      exact Finset.card_filter_add_card_filter_not _
    by_cases h1e : X₁ = ∅
    · have hsub : X ⊆ S N r (s + 1) := fun i hi => by
        rcases mem_S_split (hX hi) with h | h
        · exact h
        · have : i ∈ X₁ := mem_filter.2 ⟨hi, h⟩
          rw [h1e] at this
          simp at this
      obtain ⟨a, ha, b, hb, c, hc, q, hq, h⟩ := ih (by omega) r hr0 X (by rw [hsd]; exact hsub) h7
      rw [hsd] at hq
      exact ⟨a, ha, b, hb, c, hc, q, S_succ_sub hr hq, h⟩
    by_cases h0e : X₀ = ∅
    · have hsub : X ⊆ S N (r + 2 ^ s) (s + 1) := fun i hi => by
        rcases mem_S_split (hX hi) with h | h
        · have : i ∈ X₀ := mem_filter.2 ⟨hi, h⟩
          rw [h0e] at this
          simp at this
        · exact h
      obtain ⟨a, ha, b, hb, c, hc, q, hq, h⟩ :=
        ih (by omega) (r + 2 ^ s) hr' X (by rw [hsd]; exact hsub) h7
      rw [hsd] at hq
      exact ⟨a, ha, b, hb, c, hc, q, S_succ_sub' hr hq, h⟩
    obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.1 h1e
    obtain ⟨z, hz⟩ := Finset.ne_empty_iff_nonempty.1 h0e
    rcases (show 4 ≤ X₀.card ∨ 4 ≤ X₁.card by omega) with h4 | h4
    · -- at least four points in the lower half `S₀`, and a point `y` in the upper half
      by_cases hcap : ∃ u ∈ X₀, ∃ v ∈ X₀, ∃ w ∈ X₀, u < v ∧ v < w ∧ D N K u v w < 0
      · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, hD⟩ := hcap
        refine ⟨u, hX₀X u hu, w, hX₀X w hw, y, hX₁X y hy, v, hX (hX₀X v hv),
          Or.inl ⟨?_, ?_, ?_⟩⟩
        · exact D_pos_of_S₀ hs hr (hX₀S v hv) (hX₀S w hw) hvw (hX₁S y hy)
        · exact D_pos_of_S₀ hs hr (hX₀S u hu) (hX₀S v hv) huv (hX₁S y hy)
        · rw [D_swap23]; linarith
      · push Not at hcap
        obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h4
        set c := T.orderEmbOfFin hTc with hc_def
        have hcT : ∀ i, c i ∈ X₀ := fun i => hT (T.orderEmbOfFin_mem hTc i)
        have hcmono : StrictMono c := c.strictMono
        have hcup : ∀ i j k, i < j → j < k → 0 < D N K (c i) (c j) (c k) := by
          intro i j k hij hjk
          have h1 := hcap (c i) (hcT i) (c j) (hcT j) (c k) (hcT k) (hcmono hij) (hcmono hjk)
          have h2 := gp (c i) (hX (hX₀X _ (hcT i))) (c j) (hX (hX₀X _ (hcT j)))
            (c k) (hX (hX₀X _ (hcT k))) (hcmono hij).ne (hcmono hjk).ne
            (hcmono (hij.trans hjk)).ne
          exact lt_of_le_of_ne h1 (Ne.symm h2)
        obtain ⟨i, p, hp, hp1, hp2, hpD⟩ :=
          cup hN d (by omega) r hr0 c hcmono (by rw [hsd]; exact fun i => hX₀S _ (hcT i)) hcup
        rw [hsd] at hp
        refine ⟨c i.castSucc, hX₀X _ (hcT _), c i.succ, hX₀X _ (hcT _), y, hX₁X y hy, p,
          S_succ_sub hr hp, Or.inl ⟨?_, ?_, hpD⟩⟩
        · exact D_pos_of_S₀ hs hr hp (hX₀S _ (hcT _)) hp2 (hX₁S y hy)
        · exact D_pos_of_S₀ hs hr (hX₀S _ (hcT _)) hp hp1 (hX₁S y hy)
    · -- at least four points in the upper half `S₁`, and a point `z` in the lower half
      by_cases hcup : ∃ u ∈ X₁, ∃ v ∈ X₁, ∃ w ∈ X₁, u < v ∧ v < w ∧ 0 < D N K u v w
      · obtain ⟨u, hu, v, hv, w, hw, huv, hvw, hD⟩ := hcup
        refine ⟨u, hX₁X u hu, w, hX₁X w hw, z, hX₀X z hz, v, hX (hX₁X v hv),
          Or.inr ⟨?_, ?_, ?_⟩⟩
        · exact D_neg_of_S₁ hs hr (hX₁S v hv) (hX₁S w hw) hvw (hX₀S z hz)
        · exact D_neg_of_S₁ hs hr (hX₁S u hu) (hX₁S v hv) huv (hX₀S z hz)
        · rw [D_swap23]; linarith
      · push Not at hcup
        obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h4
        set c := T.orderEmbOfFin hTc with hc_def
        have hcT : ∀ i, c i ∈ X₁ := fun i => hT (T.orderEmbOfFin_mem hTc i)
        have hcmono : StrictMono c := c.strictMono
        have hcap : ∀ i j k, i < j → j < k → D N K (c i) (c j) (c k) < 0 := by
          intro i j k hij hjk
          have h1 := hcup (c i) (hcT i) (c j) (hcT j) (c k) (hcT k) (hcmono hij) (hcmono hjk)
          have h2 := gp (c i) (hX (hX₁X _ (hcT i))) (c j) (hX (hX₁X _ (hcT j)))
            (c k) (hX (hX₁X _ (hcT k))) (hcmono hij).ne (hcmono hjk).ne
            (hcmono (hij.trans hjk)).ne
          exact lt_of_le_of_ne h1 h2
        obtain ⟨i, p, hp, hp1, hp2, hpD⟩ := cap hN d (by omega) (r + 2 ^ s) hr' c hcmono
          (by rw [hsd]; exact fun i => hX₁S _ (hcT i)) hcap
        rw [hsd] at hp
        refine ⟨c i.castSucc, hX₁X _ (hcT _), c i.succ, hX₁X _ (hcT _), z, hX₀X z hz, p,
          S_succ_sub' hr hp, Or.inr ⟨?_, ?_, hpD⟩⟩
        · exact D_neg_of_S₁ hs hr hp (hX₁S _ (hcT _)) hp2 (hX₀S z hz)
        · exact D_neg_of_S₁ hs hr (hX₁S _ (hcT _)) hp hp1 (hX₀S z hz)

/-! ## Geometry: triangles and convex hulls -/

/-- Twice the signed area of the triangle `x y z`. -/
noncomputable def dd (x y z : ℝ²) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

lemma dd_continuous₁ (b c : ℝ²) : Continuous fun x : ℝ² => dd x b c := by unfold dd; fun_prop
lemma dd_continuous₂ (a c : ℝ²) : Continuous fun x : ℝ² => dd a x c := by unfold dd; fun_prop
lemma dd_continuous₃ (a b : ℝ²) : Continuous fun x : ℝ² => dd a b x := by unfold dd; fun_prop

lemma mem_convexHull_of_dd_pos {a b c q : ℝ²} (h1 : 0 < dd q b c) (h2 : 0 < dd a q c)
    (h3 : 0 < dd a b q) : q ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  have hsum : dd a b c = dd q b c + dd a q c + dd a b q := by unfold dd; ring
  have hΔ : 0 < dd a b c := by linarith
  have key : (dd q b c / dd a b c) • a + (dd a q c / dd a b c) • b + (dd a b q / dd a b c) • c
      = q := by
    ext k
    fin_cases k <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      unfold dd
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      ring
  rw [← key]
  have hc := convex_convexHull ℝ ({a, b, c} : Set ℝ²)
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
  have hc' : c ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := subset_convexHull ℝ _ (by simp)
  have hw : dd q b c / dd a b c + dd a q c / dd a b c + dd a b q / dd a b c = 1 := by
    field_simp; linarith
  have := hc.sum_mem (t := (univ : Finset (Fin 3)))
    (w := ![dd q b c / dd a b c, dd a q c / dd a b c, dd a b q / dd a b c]) (z := ![a, b, c])
    (by
      intro i _
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; positivity)
    (by simp [Fin.sum_univ_three, hw])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc'])
  simpa [Fin.sum_univ_three, add_assoc] using this

lemma mem_interior_of_dd_pos {a b c q : ℝ²} (h1 : 0 < dd q b c) (h2 : 0 < dd a q c)
    (h3 : 0 < dd a b q) : q ∈ interior (convexHull ℝ ({a, b, c} : Set ℝ²)) := by
  have o1 : IsOpen {x : ℝ² | 0 < dd x b c} := isOpen_lt continuous_const (dd_continuous₁ b c)
  have o2 : IsOpen {x : ℝ² | 0 < dd a x c} := isOpen_lt continuous_const (dd_continuous₂ a c)
  have o3 : IsOpen {x : ℝ² | 0 < dd a b x} := isOpen_lt continuous_const (dd_continuous₃ a b)
  have hopen : IsOpen {x : ℝ² | 0 < dd x b c ∧ 0 < dd a x c ∧ 0 < dd a b x} :=
    o1.inter (o2.inter o3)
  have hsub : {x : ℝ² | 0 < dd x b c ∧ 0 < dd a x c ∧ 0 < dd a b x} ⊆
      convexHull ℝ ({a, b, c} : Set ℝ²) := fun x hx => mem_convexHull_of_dd_pos hx.1 hx.2.1 hx.2.2
  exact interior_maximal hsub hopen ⟨h1, h2, h3⟩

lemma mem_interior_of_dd_neg {a b c q : ℝ²} (h1 : dd q b c < 0) (h2 : dd a q c < 0)
    (h3 : dd a b q < 0) : q ∈ interior (convexHull ℝ ({a, b, c} : Set ℝ²)) := by
  have e : ({a, b, c} : Set ℝ²) = {b, a, c} := Set.insert_comm a b {c}
  rw [e]
  refine mem_interior_of_dd_pos ?_ ?_ ?_ <;> unfold dd at * <;> nlinarith

lemma dd_eq_zero_of_collinear {x y z : ℝ²} (h : Collinear ℝ ({x, y, z} : Set ℝ²)) :
    dd x y z = 0 := by
  rw [collinear_iff_of_mem (p₀ := x) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r₁, hy⟩ := hv y (by simp)
  obtain ⟨r₂, hz⟩ := hv z (by simp)
  rw [vadd_eq_add] at hy hz
  unfold dd
  rw [hy, hz]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## The statement (definitions from formal-conjectures PR #6775) -/

/-- `S` is in convex position: no point of `S` is in the convex hull of the others
(`ConvexIndep` in `FormalConjecturesForMathlib`). -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

/-- No three distinct points of `A` are collinear (`NonTrilinear` in
`FormalConjecturesForMathlib`, i.e. `A.Triplewise fun x y z ↦ ¬ Collinear ℝ {x, y, z}`). -/
def NonTrilinear (A : Set ℝ²) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃z⦄, z ∈ A → x ≠ y → y ≠ z → x ≠ z →
    ¬ Collinear ℝ ({x, y, z} : Set ℝ²)

/-- The set `P` contains an empty convex `n`-gon: `n` points of `P` in convex position
whose convex hull has no point of `P` in its interior. -/
def HasEmptyConvexNGon (n : ℕ) (P : Set ℝ²) : Prop :=
  ∃ S : Finset ℝ², S.card = n ∧ ↑S ⊆ P ∧ ConvexIndep (S : Set ℝ²) ∧
    ∀ p ∈ P, p ∉ interior (convexHull ℝ (S : Set ℝ²))

/-- The set of `N` such that any `N` points in the plane, no three on a line,
contain an empty convex `k`-gon. -/
def cardSet (k : ℕ) : Set ℕ :=
  { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
    HasEmptyConvexNGon k pts }

/-! ## The Horton set as points of the plane -/

/-- The `i`-th point of the Horton set. -/
def pt (N K i : ℕ) : ℝ² := !₂[(i : ℝ), f N K i]

lemma dd_pt (N K a b c : ℕ) : dd (pt N K a) (pt N K b) (pt N K c) = D N K a b c := by
  simp [dd, pt, D]

lemma pt_injective (N K : ℕ) : Function.Injective (pt N K) := by
  intro i j h
  have := congrArg (fun p : ℝ² => p 0) h
  simpa [pt] using this

lemma mem_S_zero {M i : ℕ} (hi : i < M) : i ∈ S M 0 0 := by simp [S, hi, Nat.mod_one]

/-- **Horton (1983).** For every `n ≥ 7` and every `M` there are `M` points in the plane,
no three on a line, without an empty convex `n`-gon. -/
theorem horton {n : ℕ} (hn : 7 ≤ n) (M : ℕ) :
    ∃ pts : Finset ℝ², pts.card = M ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasEmptyConvexNGon n pts := by
  have hM : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have gp := D_ne_zero hM M le_rfl 0 (by simp)
  have mn := main hM M le_rfl 0 (by simp)
  simp only [Nat.sub_self] at gp mn
  refine ⟨(range M).image (pt M M), ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (pt_injective M M), card_range]
  · intro x hx y hy z hz hxy hyz hxz hcol
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx hy hz
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := hz
    have h0 := dd_eq_zero_of_collinear hcol
    rw [dd_pt] at h0
    exact gp a (mem_S_zero ha) b (mem_S_zero hb) c (mem_S_zero hc)
      (fun h => hxy (h ▸ rfl)) (fun h => hyz (h ▸ rfl)) (fun h => hxz (h ▸ rfl)) h0
  · rintro ⟨T, hTcard, hTsub, -, hempty⟩
    set X := (range M).filter (fun i => pt M M i ∈ T) with hX
    have hXT : X.image (pt M M) = T := by
      ext p
      simp only [hX, mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi
      · intro hp
        have : p ∈ ((range M).image (pt M M) : Set ℝ²) := hTsub hp
        simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at this
        obtain ⟨i, hi, rfl⟩ := this
        exact ⟨i, ⟨hi, hp⟩, rfl⟩
    have hXcard : X.card = n := by
      rw [← hTcard, ← hXT, card_image_of_injective _ (pt_injective M M)]
    have hXS : X ⊆ S M 0 0 := fun i hi => mem_S_zero (mem_range.1 (mem_filter.1 hi).1)
    obtain ⟨a, ha, b, hb, c, hc, q, hq, hin⟩ := mn X hXS (by omega)
    have hmem : ∀ i ∈ X, pt M M i ∈ T := fun i hi => (mem_filter.1 hi).2
    have hqpts : pt M M q ∈ (((range M).image (pt M M) : Finset ℝ²) : Set ℝ²) := by
      have : q < M := mem_range.1 (mem_filter.1 hq).1
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨q, this, rfl⟩
    apply hempty _ hqpts
    have hsub : ({pt M M a, pt M M b, pt M M c} : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact hmem a ha
      · exact hmem b hb
      · exact hmem c hc
    apply interior_mono (convexHull_mono hsub)
    rcases hin with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact mem_interior_of_dd_pos (by rwa [dd_pt]) (by rwa [dd_pt]) (by rwa [dd_pt])
    · exact mem_interior_of_dd_neg (by rwa [dd_pt]) (by rwa [dd_pt]) (by rwa [dd_pt])

/-- **Erdős 216, `erdos_216.variants.horton` of formal-conjectures PR #6775.**
For `n ≥ 7`, no number `N` forces an empty convex `n`-gon. -/
theorem cardSet_eq_empty {n : ℕ} (hn : 7 ≤ n) : cardSet n = ∅ := by
  ext M
  simp only [cardSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨pts, h1, h2, h3⟩ := horton hn M
  exact h3 (h pts h1 h2)

/-- **Erdős 216 (answer: no).** It is not true that `g(k)` exists for every `k ≥ 3`. -/
theorem erdos_216 : ¬ ∀ k ≥ 3, (cardSet k).Nonempty := fun h => by
  have := h 7 (by norm_num)
  rw [cardSet_eq_empty le_rfl] at this
  exact Set.not_nonempty_empty this

end

end Erdos216
