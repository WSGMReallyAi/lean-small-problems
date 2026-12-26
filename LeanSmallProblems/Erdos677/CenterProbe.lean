module

public import LeanSmallProblems.Erdos677.RatioGap
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# 单组碰撞的中心分数探针

在一个高度带内只取一次周期系数之比的根的有理逼近。
同一系数对的任意一次碰撞都必须落在相应的窄条内。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset Literature Period

variable {m n k A B N u v : ℕ}

/-- 正参数 k、A、B、N 的纯整数双侧逼近，相当于 |v (B / A) ^ (1 / k) − u| ≤ 1 / (N + 1)。 -/
def approx (k A B N u v : ℕ) : Prop :=
  0 < v ∧ v ≤ N ∧
    A * (u * (N + 1) - 1) ^ k ≤ B * (v * (N + 1)) ^ k ∧
    B * (v * (N + 1)) ^ k ≤ A * (u * (N + 1) + 1) ^ k

/-- 逼近只依赖系数和高度带，不依赖是否存在碰撞。 -/
theorem exists_approx (hk : 0 < k) (ha : 0 < A) (hb : 0 < B) (hN : 0 < N) :
    ∃ u v, approx k A B N u v := by
  let ξ := ((B : ℝ) / A) ^ (k : ℝ)⁻¹
  have hξ : 0 ≤ ξ := by unfold ξ; positivity
  have hp : (A : ℝ) * ξ ^ k = B := by
    rw [show ξ ^ k = (B : ℝ) / A from Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    field_simp
  obtain ⟨v,hv,hl,hd⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hN
  let u := (round (v * ξ)).natAbs
  refine ⟨u,v,hv,hl,?_⟩
  have ht : |(v : ℝ) * ξ - u| ≤ 1 / (N + 1 : ℝ) := by
    have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans hd
    rw [show (u : ℝ) = |((round (v * ξ) : ℤ) : ℝ)| by
      simp only [u,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]]
    simpa only [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg v) hξ)] using hh
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0 : ℝ) < N + 1),← abs_mul,
    abs_le] at ht
  have hlo : ((u * (N + 1) - 1 : ℕ) : ℝ) ≤ ξ * (v * (N + 1)) := by
    by_cases h : 1 ≤ u * (N + 1)
    · rw [Nat.cast_sub h]
      push_cast
      linarith [ht.1]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]; positivity
  have hhi : ξ * (v * (N + 1)) ≤ ((u * (N + 1) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [ht.2]
  have he : (A : ℝ) * (ξ * (v * (N + 1))) ^ k = B * ((v : ℝ) * (N + 1)) ^ k := by
    rw [mul_pow,← mul_assoc,hp]
  constructor
  · exact_mod_cast (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hlo k) (Nat.cast_nonneg A)).trans he.le
  · exact_mod_cast he.ge.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hhi k) (Nat.cast_nonneg A))

lemma square_products (a k : ℕ) :
    (4 * (a + 1) * (a + k)) ^ k ≤ 4 ^ k * prodI a k ^ 2 ∧
    4 ^ k * prodI a k ^ 2 ≤ (center a k ^ 2) ^ k := by
  let f (i : ℕ) := 4 * (a + i) * (a + (k + 1 - i))
  have he : ∏ i ∈ Ioc 0 k, f i = 4 ^ k * prodI a k ^ 2 := by
    have hr : ∏ i ∈ Ioc 0 k, (a + (k + 1 - i)) = ∏ i ∈ Ioc 0 k, (a + i) := by
      apply prod_bij (fun i _ ↦ k + 1 - i)
      · intro i hi
        rw [mem_Ioc] at *
        omega
      · intro i hi j hj
        rw [mem_Ioc] at hi hj
        omega
      · intro i hi
        rw [mem_Ioc] at hi
        exact ⟨k + 1 - i,mem_Ioc.mpr (by omega),by omega⟩
      · intros; rfl
    simp only [f,prod_mul_distrib,hr,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive]
    ring
  have h (i : ℕ) (hi : i ∈ Ioc 0 k) : 4 * (a + 1) * (a + k) ≤ f i ∧ f i ≤ center a k ^ 2 := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hh : k + 1 - i + i = k + 1 := by omega
    have hh' : k + 1 - i = 1 + (k - i) := by omega
    unfold center f
    constructor
    · have hd := Nat.mul_le_mul_right (k - i) (show 1 ≤ i by omega)
      rw [hh']
      nlinarith only [congrArg (· + 0) hh,hh',hd]
    · have ht : center a k = (a + i) + (a + (k + 1 - i)) := by unfold center; omega
      rw [show 2 * a + k + 1 = _ from ht]
      exact four_mul_le_sq_add _ _
  rw [← he]
  constructor
  · simpa only [prod_const,Nat.card_Ioc,Nat.sub_zero] using
      (prod_le_prod fun i hi ↦ (h i hi).1)
  · simpa only [prod_const,Nat.card_Ioc,Nat.sub_zero] using
      (prod_le_prod fun i hi ↦ (h i hi).2)

private lemma left_of_power {r s : ℕ} (hk : 0 < k) (hm : n ≤ m) (ha : 0 < A)
    (hp : prodI m k * A = prodI n k * B) (hl : B * s ^ k ≤ A * r ^ k) :
    s * center m k ≤ r * center n k := by
  have hn : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn ha)
  calc
    _ = (center m k ^ k * prodI n k) * (A * s ^ k) := by ring
    _ ≤ (center n k ^ k * prodI m k) * (A * s ^ k) :=
      Nat.mul_le_mul_right _ (center_power k hm)
    _ = center n k ^ k * prodI n k * (B * s ^ k) := by
      rw [show center n k ^ k * prodI m k * (A * s ^ k) =
        center n k ^ k * (prodI m k * A) * s ^ k by ring,hp]
      ring
    _ ≤ center n k ^ k * prodI n k * (A * r ^ k) := Nat.mul_le_mul_left _ hl
    _ = _ := by ring

private lemma right_of_power {r s : ℕ} (hk : 0 < k) (ha : 0 < A)
    (hp : prodI m k * A = prodI n k * B) (hl : A * r ^ k ≤ B * s ^ k) :
    r * center n k ^ 2 ≤ s * center m k * center n k + r * (k - 1) ^ 2 := by
  have hn : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have hw : r ^ k * prodI n k ≤ s ^ k * prodI m k := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = A * r ^ k * prodI n k := by ring
      _ ≤ B * s ^ k * prodI n k := Nat.mul_le_mul_right _ hl
      _ = s ^ k * (prodI n k * B) := by ring
      _ = _ := by rw [← hp]; ring
  have hs : r ^ 2 * (4 * (n + 1) * (n + k)) ≤ (s * center m k) ^ 2 := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    calc
      _ = (r ^ 2) ^ k * (4 * (n + 1) * (n + k)) ^ k := mul_pow _ _ _
      _ ≤ (r ^ 2) ^ k * (4 ^ k * prodI n k ^ 2) := Nat.mul_le_mul_left _ (square_products _ _).1
      _ = 4 ^ k * (r ^ k * prodI n k) ^ 2 := by ring
      _ ≤ 4 ^ k * (s ^ k * prodI m k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
      _ = (s ^ 2) ^ k * (4 ^ k * prodI m k ^ 2) := by ring
      _ ≤ (s ^ 2) ^ k * (center m k ^ 2) ^ k := Nat.mul_le_mul_left _ (square_products _ _).2
      _ = _ := by ring
  rcases le_or_gt (r * center n k) (s * center m k) with h|h
  · rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
  have hr : 0 < r := Nat.pos_of_mul_pos_right h.bot_lt
  have ht : center n k ^ 2 = 4 * (n + 1) * (n + k) + (k - 1) ^ 2 := by
    unfold center
    rw [show 2 * n + k + 1 = 2 * n + (k - 1) + 1 + 1 by omega,
      show n + k = n + (k - 1) + 1 by omega]
    ring
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    _ = r ^ 2 * (4 * (n + 1) * (n + k)) + r ^ 2 * (k - 1) ^ 2 := by rw [ht]; ring
    _ ≤ (s * center m k) * (r * center n k) + r ^ 2 * (k - 1) ^ 2 := by
      exact Nat.add_le_add_right (hs.trans (by rw [sq]; exact Nat.mul_le_mul_left _ h.le)) _
    _ = _ := by ring

/-- 双侧误差。以 Y 表示左中心，误差一侧至多 Y / (N + 1)，另一侧多出 4v(k−1)²/Y。 -/
theorem center_probe (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : approx k (coef n m k) (coef m n k) N u v) :
    v * center m k * (N + 1) ≤ u * center n k * (N + 1) + center n k ∧
    u * center n k ^ 2 * (N + 1) ≤ v * center m k * center n k * (N + 1) +
      center n k ^ 2 + 4 * v * (N + 1) * (k - 1) ^ 2 := by
  obtain ⟨_,_,hl,hu⟩ := ha
  have hp := (exact_ratio _ _ _).mp he
  have ha' := coef_pos n m k
  have hb := (Signal.coef_le hk hm).trans (lcmUpto_le_four_pow k)
  have hr : u * (N + 1) - 1 ≤ 4 * (v * (N + 1)) := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    rw [mul_pow]
    exact ((Nat.le_mul_of_pos_left _ ha').trans hl).trans (Nat.mul_le_mul_right _ hb)
  have hls := left_of_power hk (show n ≤ m by omega) ha' hp hu
  have hrs := right_of_power hk ha' hp hl
  constructor
  · linarith only [hls]
  · have h₀ : u * (N + 1) ≤ (u * (N + 1) - 1) + 1 := by omega
    linarith only [hrs,Nat.mul_le_mul_right (center n k ^ 2) h₀,
      Nat.mul_le_mul_right ((k - 1) ^ 2) hr]

lemma band_convex {Y : ℕ} (hk : 0 < k) (hx : 0 < Y) (hl : k * N ≤ Y) (hu : Y ≤ 4 * k * N)
    (hv : v ≤ N) :
    Y ^ 2 + 4 * v * (N + 1) * (k - 1) ^ 2 < 5 * k * (N + 1) * Y := by
  have hg : Y ^ 2 + 4 * (k * N) ^ 2 ≤ 5 * (k * N) * Y := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
    have hh : Y ≤ 4 * (k * N) := by rw [← mul_assoc]; exact hu
    nlinarith only [Nat.mul_le_mul_left d hh,congrArg (· * Y) hd,congrArg (· * (k * N)) hd]
  have hu' : 4 * N * k ^ 2 < 5 * k * Y := by
    linarith only [Nat.mul_le_mul_left k hl,Nat.mul_pos hk hx]
  calc
    _ ≤ Y ^ 2 + 4 * N * (N + 1) * k ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv))
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) _
    _ < _ := by linarith only [hg,hu']

/-- 固定一个高度带和一对周期系数，所有可能碰撞服从同一对严格不等式。 -/
theorem sharp_band {c : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k)
    (ha : approx k (coef n m k) (coef m n k) N u v)
    (hl : k * N ≤ center n k) (hu : center n k ≤ c * k * N) (hc : c ≤ 4) :
    v * center m k < u * center n k + c * k ∧ u * center n k < v * center m k + 5 * k := by
  obtain ⟨h₁,h₂⟩ := center_probe hk hm he ha
  have hy : 0 < center n k := by unfold center; omega
  have h₃ : center n k < c * k * (N + 1) := hu.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self _) (Nat.pos_of_mul_pos_right (hy.trans_le hu)))
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := N + 1)
    rw [add_mul]
    exact h₁.trans_lt (Nat.add_lt_add_left h₃ _)
  · have h₄ := band_convex hk hy hl (hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)))
      ha.2.1
    apply Nat.lt_of_mul_lt_mul_right (a := center n k * (N + 1))
    linarith only [h₂,h₄]

theorem band (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (ha : approx k (coef n m k) (coef m n k) N u v)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N) :
    v * center m k < u * center n k + 2 * k ∧ u * center n k < v * center m k + 5 * k := by
  exact sharp_band hk hm he ha hl hu (by decide)

theorem band_dist (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (ha : approx k (coef n m k) (coef m n k) N u v)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N) :
    Nat.dist (u * center n k) (v * center m k) < 5 * k := by
  obtain ⟨h₁,h₂⟩ := band hk hm he ha hl hu
  unfold Nat.dist
  omega

variable {a b q : ℕ}

/-- 偏差加 2k，再取模 2q。只需代表元 a、b，不需要实际起点。 -/
def mark (a b k q u v : ℕ) : ℕ :=
  ((((u * center b k + 2 * k : ℕ) : ℤ) - ↑(v * center a k)) % ↑(2 * q : ℕ)).toNat

theorem lock_of_band
    (h₁ : v * center m k < u * center n k + 2 * k)
    (h₂ : u * center n k < v * center m k + 5 * k)
    (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q]) (hq : 7 * k ≤ 2 * q) :
    0 < mark a b k q u v ∧ mark a b k q u v < 7 * k ∧
    u * center n k + 2 * k = v * center m k + mark a b k q u v := by
  have h₃ : u * center n k + 2 * k ≡ u * center b k + 2 * k [MOD 2 * q] :=
    ((((hnb.mul_left' 2).add_right k).add_right 1).mul_left u).add_right _
  have h₄ : v * center m k ≡ v * center a k [MOD 2 * q] :=
    (((hma.mul_left' 2).add_right k).add_right 1).mul_left v
  have hr := (Int.natCast_modEq_iff.mpr h₃).sub (Int.natCast_modEq_iff.mpr h₄)
  unfold Int.ModEq at hr
  unfold mark
  rw [← hr,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- 若 2q ≥ 7k，模 q 的两个起点剩余类把窄条锁定为至多一条直线。 -/
theorem lock (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (ha : approx k (coef n m k) (coef m n k) N u v)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q]) (hq : 7 * k ≤ 2 * q) :
    0 < mark a b k q u v ∧ mark a b k q u v < 7 * k ∧
    u * center n k + 2 * k = v * center m k + mark a b k q u v := by
  exact (band hk hm he ha hl hu).elim fun h₁ h₂ ↦ lock_of_band h₁ h₂ hma hnb hq

/-- 对固定周期类和整段高度的充分排除条件。 -/
theorem exclude_band (hk : 0 < k) (hm : n + k ≤ m) (hq : Nat.lcmUpto (k - 1) ∣ q)
    (hsize : 7 * k ≤ 2 * q) (hma : m ≡ a [MOD q]) (hnb : n ≡ b [MOD q])
    (ha : approx k (coef b a k) (coef a b k) N u v)
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hbad : mark a b k q u v = 0 ∨ 7 * k ≤ mark a b k q u v) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have ht : approx k (coef n m k) (coef m n k) N u v := by
    simpa only [coef,periodic (hma.of_dvd hq),periodic (hnb.of_dvd hq)] using! ha
  obtain ⟨h₁,h₂,_⟩ := lock hk hm he ht hl hu hma hnb hsize
  omega

section Secant

open Real

private lemma log_shift {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    t / (x + t) * log (x / y) ≤ log (x * (y + t) / ((x + t) * y)) ∧
    (x ≠ y → t / (x + t) * log (x / y) < log (x * (y + t) / ((x + t) * y))) := by
  by_cases h : x = y
  · subst y
    simp [div_self hx.ne',mul_comm (x + t) x,div_self (show x * (x + t) ≠ 0 by positivity)]
  have hn : 1 ≠ x / y := by rwa [ne_eq,eq_div_iff hy.ne',one_mul,eq_comm]
  have hh : x / (x + t) * log 1 + t / (x + t) * log (x / y) <
      log (x / (x + t) * 1 + t / (x + t) * (x / y)) :=
    strictConcaveOn_log_Ioi.2 (by norm_num : (0 : ℝ) < 1) (div_pos hx hy) hn
      (by positivity) (by positivity) (by field_simp)
  rw [log_one,mul_zero,zero_add,
    show x / (x + t) * 1 + t / (x + t) * (x / y) = x * (y + t) / ((x + t) * y) by field_simp] at hh
  exact ⟨hh.le,fun _ ↦ hh⟩

/-- x 单调不减，各项比 x / y 单调不增，且 x,y 非全等。
同加正常数后，乘积比严格小于原乘积比和 1 中的较大者。 -/
theorem shift_compare {S : Finset ℕ} {x y : ℕ → ℝ} {t : ℝ}
    (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i) (ht : 0 < t)
    (hm : MonotoneOn x S) (hr : AntitoneOn (fun i ↦ x i / y i) S)
    (hne : ∃ i ∈ S, x i ≠ y i) :
    (∏ i ∈ S, (x i + t)) * (∏ i ∈ S, y i) < (∏ i ∈ S, x i) * (∏ i ∈ S, (y i + t)) ∨
    (∏ i ∈ S, (x i + t)) < ∏ i ∈ S, (y i + t) := by
  let c i := t / (x i + t)
  let r i := log (x i / y i)
  let f i := x i * (y i + t) / ((x i + t) * y i)
  have hc : AntitoneOn c S := by
    intro i hi j hj hij
    exact div_le_div_of_nonneg_left ht.le (add_pos (hx _ hi) ht)
      (add_le_add_left (hm hi hj hij) _)
  have he : AntitoneOn r S := by
    intro i hi j hj hij
    exact log_le_log (div_pos (hx _ hj) (hy _ hj)) (hr hi hj hij)
  obtain ⟨a,ha,hneq⟩ := hne
  have hcard : 0 < (#S : ℝ) := by exact_mod_cast card_pos.mpr ⟨a,ha⟩
  have hc₀ : 0 ≤ ∑ i ∈ S, c i :=
    sum_nonneg fun i hi ↦ (div_pos ht (add_pos (hx i hi) ht)).le
  have hc₁ : (∑ i ∈ S, c i) ≤ (#S : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i hi ↦
        (div_le_one (add_pos (hx i hi) ht)).mpr (le_add_of_nonneg_left (hx _ hi).le)
      _ = _ := by simp
  have hg : (∑ i ∈ S, c i) * (∑ i ∈ S, r i) < (#S : ℝ) * ∑ i ∈ S, log (f i) :=
    (hc.monovaryOn he).sum_mul_sum_le_card_mul_sum.trans_lt (mul_lt_mul_of_pos_left (sum_lt_sum
      (fun i hi ↦ (log_shift (hx i hi) (hy i hi) ht).1)
      ⟨a,ha,(log_shift (hx a ha) (hy a ha) ht).2 hneq⟩) hcard)
  have hf (i) (hi : i ∈ S) : 0 < f i :=
    div_pos (mul_pos (hx _ hi) (add_pos (hy _ hi) ht))
      (mul_pos (add_pos (hx _ hi) ht) (hy _ hi))
  rw [← log_prod fun i hi ↦ (hf i hi).ne'] at hg
  have hf' : (∏ i ∈ S, f i) = (∏ i ∈ S, x i) * (∏ i ∈ S, (y i + t)) /
      ((∏ i ∈ S, (x i + t)) * (∏ i ∈ S, y i)) := by
    unfold f; rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
  have hx' : 0 < ∏ i ∈ S, (x i + t) := prod_pos fun i hi ↦ add_pos (hx i hi) ht
  rcases le_total 0 (∑ i ∈ S, r i) with h|h
  · left
    have h₀ : 0 < log (∏ i ∈ S, f i) := pos_of_mul_pos_right
      ((mul_nonneg hc₀ h).trans_lt hg) hcard.le
    have hs := (log_pos_iff (prod_pos hf).le).mp h₀
    rw [hf'] at hs
    exact (one_lt_div (mul_pos hx' (prod_pos hy))).mp hs
  · right
    have hs := lt_of_mul_lt_mul_left
      ((mul_le_mul_of_nonpos_right hc₁ h).trans_lt hg) hcard.le
    unfold r at hs
    rw [← log_prod fun i hi ↦ (div_pos (hx i hi) (hy i hi)).ne',prod_div_distrib] at hs
    have hs' := (log_lt_log_iff (div_pos (prod_pos hx) (prod_pos hy)) (prod_pos hf)).mp hs
    rw [hf',div_lt_div_iff₀ (prod_pos hy) (mul_pos hx' (prod_pos hy))] at hs'
    apply lt_of_mul_lt_mul_left _ (mul_pos (prod_pos hx) (prod_pos hy)).le
    simpa only [mul_comm,mul_assoc,mul_left_comm] using hs'

variable {d e : ℕ}

/-- 移动后乘积比严格小于原比与 (d / e) ^ k 中的较大者。 -/
theorem secant_compare (hk : 2 ≤ k) (hm : n < m) (hd : 0 < d) (he : 0 < e) :
    prodI (m + d) k * prodI n k < prodI m k * prodI (n + e) k ∨
    e ^ k * prodI (m + d) k < d ^ k * prodI (n + e) k := by
  let S := Ioc 0 k
  let x (i : ℕ) : ℕ := e * (m + i)
  let y (i : ℕ) : ℕ := d * (n + i)
  have hx (i) (hi : i ∈ S) : 0 < (x i : ℝ) := by
    have hi' := (mem_Ioc.mp hi).1
    unfold x
    positivity
  have hy (i) (hi : i ∈ S) : 0 < (y i : ℝ) := by
    have hi' := (mem_Ioc.mp hi).1
    unfold y
    positivity
  have hx' : MonotoneOn (fun i ↦ (x i : ℝ)) S := by
    intro i _ j _ hij
    change (x i : ℝ) ≤ x j
    unfold x
    exact_mod_cast Nat.mul_le_mul_left e (Nat.add_le_add_left hij m)
  have hr : AntitoneOn (fun i ↦ (x i : ℝ) / y i) S := by
    intro i hi j hj hij
    apply (div_le_div_iff₀ (hy _ hj) (hy _ hi)).mpr
    suffices x j * y i ≤ x i * y j by exact_mod_cast this
    have aux : (m + j) * (n + i) ≤ (m + i) * (n + j) := by
      obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le hm.le
      rw [h]
      linarith only [Nat.mul_le_mul_left r hij]
    unfold x y
    simpa only [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_le_mul_left (e * d) aux
  have hn : ∃ i ∈ S, (x i : ℝ) ≠ y i := by
    by_contra! h
    have h₁ : x 1 = y 1 := by exact_mod_cast h 1 (mem_Ioc.mpr (by omega))
    have h₂ : x 2 = y 2 := by exact_mod_cast h 2 (mem_Ioc.mpr (by omega))
    unfold x y at *
    have he' : e = d := by linarith only [h₁,h₂]
    rw [he'] at h₁
    exact (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hm 1) hd).ne h₁.symm
  have hs : (∏ i ∈ S, (x i + d * e)) * (∏ i ∈ S, y i) <
      (∏ i ∈ S, x i) * (∏ i ∈ S, (y i + d * e)) ∨
      (∏ i ∈ S, (x i + d * e)) < ∏ i ∈ S, (y i + d * e) := by
    exact_mod_cast shift_compare hx hy (by positivity : (0 : ℝ) < ↑(d * e)) hx' hr hn
  have hu (i : ℕ) : x i + d * e = e * (m + d + i) := by unfold x; ring
  have hv (i : ℕ) : y i + d * e = d * (n + e + i) := by unfold y; ring
  simp only [hu,hv] at hs
  simp only [x,y,S,prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive] at hs
  refine hs.imp_left fun h ↦ ?_
  apply Nat.lt_of_mul_lt_mul_left (a := e ^ k * d ^ k)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- 已到达或低于指定比值时，沿斜率至多为其 k 次方根的方向前进，严格低于目标。 -/
theorem secant_threshold (hk : 2 ≤ k) (hm : n < m) (hd : 0 < d) (he : 0 < e)
    (ha : 0 < A) (hr : A * d ^ k ≤ B * e ^ k) (hp : prodI m k * A ≤ prodI n k * B) :
    prodI (m + d) k * A < prodI (n + e) k * B := by
  rcases secant_compare hk hm hd he with h|h
  · apply Nat.lt_of_mul_lt_mul_left (a := prodI n k)
    calc
      _ = prodI (m + d) k * prodI n k * A := by ring
      _ < prodI m k * prodI (n + e) k * A := Nat.mul_lt_mul_of_pos_right h ha
      _ = prodI m k * A * prodI (n + e) k := by ring
      _ ≤ prodI n k * B * prodI (n + e) k := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  · apply Nat.lt_of_mul_lt_mul_left (a := e ^ k)
    calc
      _ = e ^ k * prodI (m + d) k * A := by ring
      _ < d ^ k * prodI (n + e) k * A := Nat.mul_lt_mul_of_pos_right h ha
      _ = A * d ^ k * prodI (n + e) k := by ring
      _ ≤ B * e ^ k * prodI (n + e) k := Nat.mul_le_mul_right _ hr
      _ = _ := by ring

/-- 沿斜率 d / e 走一步。若斜率不大于原乘积比的 k 次方根，乘积比严格下降。 -/
theorem secant_drop (hk : 2 ≤ k) (hm : n < m) (hd : 0 < d) (he : 0 < e)
    (hp : d ^ k * prodI n k ≤ e ^ k * prodI m k) :
    prodI (m + d) k * prodI n k < prodI m k * prodI (n + e) k := by
  rw [mul_comm (prodI m k)]
  exact secant_threshold hk hm hd he
    (by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
    (by rw [mul_comm _ (d ^ k),mul_comm _ (e ^ k)]; exact hp) (mul_comm _ _).le

/-- 周期系数和直线截距给定时，所有低于或等于根的有理斜率都至多有一解。 -/
theorem line_unique {m' n' : ℕ} (hk : 2 ≤ k) (hm : n < m)
    (ha : 0 < A) (hv : 0 < v) (happrox : A * u ^ k ≤ B * v ^ k)
    (hp : prodI m k * A = prodI n k * B) (hp' : prodI m' k * A = prodI n' k * B)
    (hline : u * center n k + v * center m' k = u * center n' k + v * center m k)
    (hn : n ≤ n') : m = m' ∧ n = n' := by
  have he : u * n + v * m' = u * n' + v * m := by unfold center at hline; linarith only [hline]
  have hle : m ≤ m' := by
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [he,Nat.mul_le_mul_left u hn]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hde : v * d = u * e := by linarith only [he]
  by_cases h : e = 0
  · have : d = 0 := by simpa [h,hv.ne'] using hde
    simp [this,h]
  have he' : 0 < e := Nat.pos_of_ne_zero h
  have hd' : 0 < d := by
    by_contra! hzero
    rw [show d = 0 by omega,Nat.add_zero,hp] at hp'
    have hinc : prodI n k < prodI (n + e) k := by
      rw [← consecutive,← consecutive]
      apply prod_lt_prod_of_nonempty₀ _ _ ⟨1,mem_Ioc.mpr (by omega)⟩
      · intro i hi; have := (mem_Ioc.mp hi).1; omega
      · intro i _; omega
    have hb : 0 < B := Nat.pos_of_mul_pos_left (hp ▸ Nat.mul_pos
      (show 0 < prodI m k by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _) ha)
    exact (Nat.mul_lt_mul_of_pos_right hinc hb).ne hp'
  have hstep : A * d ^ k ≤ B * e ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hv : 0 < v ^ k)
    calc
      _ = A * (v * d) ^ k := by rw [mul_pow]; ring
      _ = A * u ^ k * e ^ k := by rw [hde,mul_pow]; ring
      _ ≤ B * v ^ k * e ^ k := Nat.mul_le_mul_right _ happrox
      _ = _ := by ring
  exact ((secant_threshold hk hm hd' he' ha hstep hp.le).ne hp').elim

end Secant

/-- 若一对给定系数在该高度带内有满足方向条件的下逼近，则同余类内至多一组碰撞。
此处只需系数相同，q 不必是全周期。exists_approx 本身并不保证下逼近。 -/
theorem band_unique {m' n' : ℕ} (hk : 2 ≤ k) (hq : 7 * k ≤ 2 * q)
    (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (he : lcmInterval m k = lcmInterval n k) (he' : lcmInterval m' k = lcmInterval n' k)
    (hA : coef n' m' k = coef n m k) (hB : coef m' n' k = coef m n k)
    (hmq : m' ≡ m [MOD q]) (hnq : n' ≡ n [MOD q])
    (hl : k * N ≤ center n k) (hu : center n k ≤ 2 * k * N)
    (hl' : k * N ≤ center n' k) (hu' : center n' k ≤ 2 * k * N)
    (ha : approx k (coef n m k) (coef m n k) N u v)
    (hside : coef n m k * u ^ k ≤ coef m n k * v ^ k) :
    m = m' ∧ n = n' := by
  have ha' : approx k (coef n' m' k) (coef m' n' k) N u v := by rwa [hA,hB]
  have hp := (exact_ratio _ _ _).mp he
  have hp' := (exact_ratio _ _ _).mp he'
  rw [hA,hB] at hp'
  have h₁ := (lock (by omega) hm he ha hl hu (Nat.ModEq.refl m) (Nat.ModEq.refl n) hq).2.2
  have h₂ := (lock (by omega) hm' he' ha' hl' hu' hmq hnq hq).2.2
  have hc : u * center n k + v * center m' k = u * center n' k + v * center m k := by
    omega
  rcases le_total n n' with hn|hn
  · exact line_unique hk (by omega) (coef_pos _ _ _) ha.1 hside hp hp' hc hn
  · obtain ⟨h,h'⟩ := line_unique hk (by omega) (coef_pos _ _ _) ha.1 hside hp' hp hc.symm hn
    exact ⟨h.symm,h'.symm⟩

end Erdos677.RatioGap
