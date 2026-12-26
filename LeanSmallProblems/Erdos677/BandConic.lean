module

public import LeanSmallProblems.Erdos677.AdjustedRatio
public import LeanSmallProblems.Erdos677.QuadraticLock

/-!
# 任意高度的二次筛

同一对周期系数确定两次有理逼近。左中心较小时，模数本身已确定两端起点。
左中心较大时，所有碰撞同时服从一条直线和一条常数项非零的二次曲线。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {m n k a b q r s u v A B N : ℕ}

theorem adjusted_bounds (hk : 0 < k) (hn : n ≤ m) (he : prodI m k * A = prodI n k * B) :
    A ^ 2 * adj m k ^ k ≤ B ^ 2 * adj n k ^ k ∧
    B ^ 2 * (adj n k * (4 * floorSq n k ^ 2)) ^ k ≤
      A ^ 2 * (adj m k * (4 * floorSq n k ^ 2 + (k - 1)^4)) ^ k := by
  have hp : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have hh := congrArg (· ^ 2) he
  rw [mul_pow,mul_pow] at hh
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
    calc
      _ = A^2 * (adj m k ^ k * prodI n k ^ 2) := by ring
      _ ≤ A^2 * (adj n k ^ k * prodI m k ^ 2) := Nat.mul_le_mul_left _ (adj_ratio hk hn)
      _ = _ := by linarith only [congrArg (adj n k ^ k * ·) hh]
  · let w := 4 * floorSq n k ^ 2 + (k - 1)^4
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
    calc
      _ = B^2 * (4 * adj n k * floorSq n k ^ 2)^k * prodI n k ^ 2 := by ring
      _ ≤ B^2 * (w^k * 12^k * prodI n k ^ 2) * prodI n k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (adj_lower_four n hk))
      _ = (A^2 * w^k) * (12^k * prodI m k ^ 2) * prodI n k ^ 2 := by
        linarith only [congrArg (fun z ↦ w^k * 12^k * prodI n k ^ 2 * z) hh]
      _ ≤ (A^2 * w^k) * (adj m k ^ k) * prodI n k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (adj_upper m hk))
      _ = _ := by unfold w; rw [mul_pow (adj m k)]; ring

theorem band_of_adjusted (hk : 2 ≤ k) (ha : 0 < A)
    (hc : center m k ≤ 4 * center n k)
    (h₁ : A * adj m k ^ k ≤ B * adj n k ^ k)
    (h₂ : B * (adj n k * (4 * floorSq n k ^ 2)) ^ k ≤
      A * (adj m k * (4 * floorSq n k ^ 2 + (k - 1) ^ 4)) ^ k)
    (hy : 2 * (k - 1) ≤ center n k)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hr : approx k A B (16 * N ^ 2) r s) :
    s * adj m k < r * adj n k + (k ^ 2 - 1) ∧ r * adj n k < s * adj m k + 343 * k ^ 2 := by
  have h₀ : 0 < k := by omega
  have hw : adj m k ≤ 48 * center n k ^ 2 := by
    unfold adj
    exact (Nat.sub_le _ _).trans (by linarith only [Nat.pow_le_pow_left hc 2])
  have hf : 3 * center n k ^ 2 ≤ 4 * floorSq n k := by
    unfold floorSq
    have h : 4 * (k - 1)^2 ≤ center n k ^ 2 := by linarith only [Nat.pow_le_pow_left hy 2]
    omega
  have hb : 9 * center n k ^ 4 ≤ 4 * (4 * floorSq n k ^ 2) := by
    linarith only [Nat.pow_le_pow_left hf 2]
  have hh : 0 < 4 * floorSq n k ^ 2 := by rw [floorSq_eq n h₀]; positivity
  exact quadratic_band hk ha hl hu (Nat.sub_le _ _) hw hb hh h₁ h₂ hr

theorem collision_band (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hy : 2 * (k - 1) ≤ center n k)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hr : approx k (coef n m k ^ 2) (coef m n k ^ 2) (16 * N ^ 2) r s) :
    s * adj m k < r * adj n k + (k ^ 2 - 1) ∧ r * adj n k < s * adj m k + 343 * k ^ 2 := by
  have ht := adjusted_bounds (by omega) (by omega : n ≤ m) ((exact_ratio _ _ _).mp he)
  exact band_of_adjusted hk (pow_pos (coef_pos _ _ _) 2) (center_le_four (by omega) hm he.dvd)
    ht.1 ht.2 hy hl hu hr

def intercept (a b k q u v : ℕ) : ℤ := (mark a b k q u v : ℤ) - 2 * k

def probes (a b k q N u v r s : ℕ) : Prop :=
  Nat.lcmUpto (k - 1) ∣ q ∧ 29 * k ^ 2 ≤ q ∧
    approx k (coef b a k) (coef a b k) N u v ∧
    approx k (coef b a k ^ 2) (coef a b k ^ 2) (16 * N ^ 2) r s

theorem probes_exist (a b : ℕ) (hk : 2 ≤ k) (hN : 0 < N)
    (hp : Nat.lcmUpto (k - 1) ∣ q) (hq : 29 * k ^ 2 ≤ q) :
    ∃ u v r s, probes a b k q N u v r s := by
  have ha := coef_pos b a k
  have hb := coef_pos a b k
  obtain ⟨u,v,hu⟩ := exists_approx (by omega : 0 < k) ha hb hN
  obtain ⟨r,s,hr⟩ := exists_approx (by omega : 0 < k) (pow_pos ha 2) (pow_pos hb 2)
    (show 0 < 16 * N ^ 2 by positivity)
  exact ⟨u,v,r,s,hp,hq,hu,hr⟩

theorem band_equations (hk : 2 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (hy : 2 * (k - 1) ≤ center n k)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q]) (hp : probes a b k q N u v r s) :
    0 < mark a b k q u v ∧ mark a b k q u v < 7 * k ∧
    0 < squareMark a b k q r s ∧ squareMark a b k q r s < 344 * k ^ 2 ∧
    conicConst a b k q r s ≠ 0 ∧
    (u : ℤ) * center n k - (v : ℤ) * center m k = intercept a b k q u v ∧
    (r : ℤ) * center n k ^ 2 - (s : ℤ) * center m k ^ 2 = conicConst a b k q r s := by
  obtain ⟨hd,hq,h₁,h₂⟩ := hp
  have hx : approx k (coef n m k) (coef m n k) N u v := by
    simpa only [coef,periodic (hma.of_dvd hd),periodic (hnb.of_dvd hd)] using! h₁
  have hz : approx k (coef n m k ^ 2) (coef m n k ^ 2) (16 * N ^ 2) r s := by
    simpa only [coef,periodic (hma.of_dvd hd),periodic (hnb.of_dvd hd)] using! h₂
  obtain ⟨h₃,h₄,h₅⟩ := lock (by omega) hm he hx hl hu hma hnb (by nlinarith)
  obtain ⟨h₆,h₇⟩ := collision_band hk hm he hy hl hu hz
  obtain ⟨h₈,h₉,h₁₀⟩ := square_lock hk hq hma hnb h₆ h₇
  refine ⟨h₃,h₄,h₈,h₉,conic_ne (by omega) hz.1 h₈ h₁₀,?_,conic_eq h₁₀⟩
  unfold intercept
  zify at h₅
  linarith only [h₅]

/-- 较小中心时，两个标准代表元已经是起点。 -/
theorem small_centers (hk : 2 ≤ k) (hq : 29 * k ^ 2 ≤ q) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) (hy : center n k < 2 * (k - 1))
    (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q]) : m = a % q ∧ n = b % q := by
  have hx := center_le_four (by omega) hm he.dvd
  have hs : 8*k ≤ q := by nlinarith
  unfold center at hy hx
  exact ⟨(Nat.mod_eq_of_lt (by omega : m < q)).symm.trans hma,
    (Nat.mod_eq_of_lt (by omega : n < q)).symm.trans hnb⟩

theorem conic_pos (hk : 2 ≤ k) (hm : n + k ≤ m) (hs : 0 < s)
    (hp : 0 < squareMark a b k q r s)
    (he : r * adj n k + (k ^ 2 - 1) = s * adj m k + squareMark a b k q r s) :
    s < r ∧ 0 < conicConst a b k q r s := by
  have h : adj n k + k ^ 2 ≤ adj m k := by
    rw [adj_eq n (by omega),adj_eq m (by omega)]
    nlinarith only [Nat.pow_le_pow_left hm 2,Nat.mul_le_mul_right (k+1) hm,
      Nat.zero_le (n * k), Nat.zero_le (k^2), Nat.zero_le k]
  have hsr : s < r := by
    by_contra! hle
    have h' := Nat.mul_le_mul_left s h
    rw [mul_add] at h'
    have := Nat.mul_le_mul_right (adj n k) hle
    have := Nat.le_mul_of_pos_left (k^2) hs
    omega
  refine ⟨hsr,?_⟩
  have ht := conic_eq he
  have hu := congrArg (s * ·) (adj_add m k)
  have hv := congrArg (r * ·) (adj_add n k)
  have hx := Nat.mul_le_mul_right (k^2-1) hsr
  zify at hu hv he hx hp
  linarith only [ht,hu,hv,he,hx,hp]

end Erdos677.RatioGap
