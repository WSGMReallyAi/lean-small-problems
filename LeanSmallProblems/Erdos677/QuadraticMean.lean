module

public import LeanSmallProblems.Erdos677.RatioGap
public import Mathlib.Analysis.MeanInequalities

/-!
# 对称乘积的二次均值修正

配对值的算术平均恰好等于校正后的中心平方。将每个值与它在取值区间
中点的镜像相乘，再用一次算术几何均值不等式，误差只需支付区间宽度的平方。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset Literature

def adj (n k : ℕ) := 3 * center n k ^ 2 - (k ^ 2 - 1)
def floorSq (n k : ℕ) := center n k ^ 2 - (k - 1) ^ 2
def adjPair (n k i : ℕ) := 12 * (n+i) * (n+(k+1-i))

theorem adjPair_prod (n k : ℕ) : (∏ i ∈ Ioc 0 k, adjPair n k i) = 12 ^ k * (prodI n k) ^ 2 := by
  have hr : ∏ i ∈ Ioc 0 k, (n + (k+1-i)) = ∏ i ∈ Ioc 0 k, (n + i) := by
    apply prod_bij (fun i _ ↦ k+1-i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi j hj hij
      rw [mem_Ioc] at hi hj
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨k+1-i,mem_Ioc.mpr (by omega),by omega⟩
    · intros
      rfl
  simp only [adjPair,prod_mul_distrib,hr,prod_const,Nat.card_Ioc,Nat.sub_zero,consecutive]
  ring

theorem adj_eq (n : ℕ) {k : ℕ} (hk : 0 < k) :
    adj n k = 12*n^2 + 12*n*(k+1) + 2*(k+1)*(k+2) := by
  have ht := Nat.sub_add_cancel (show 1 ≤ k ^ 2 from Nat.pow_pos hk)
  have hle : k ^ 2 ≤ center n k ^ 2 := Nat.pow_le_pow_left (by unfold center; omega) 2
  rw [adj,Nat.sub_eq_iff_eq_add (by omega),center]
  linarith only [ht]

private lemma sum_linear (n k : ℕ) :
    ∑ i ∈ Ioc 0 k, 12 * (n + i) = 12*n*k + 6*k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le k),ih]
    ring

theorem adjPair_sum (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (∑ i ∈ Ioc 0 k, adjPair n k i) = k * adj n k := by
  rw [adj_eq n hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hu (i : ℕ) (hi : i ∈ Ioc 0 k) :
        adjPair n (k+1) i = adjPair n k i + 12 * (n+i) := by
      rw [mem_Ioc] at hi
      rw [adjPair,adjPair,show k+1+1-i = k+1-i+1 by omega]
      ring
    rw [sum_Ioc_succ_top (Nat.zero_le k),sum_congr rfl hu,sum_add_distrib,ih,sum_linear,
      adjPair,show k+1+1-(k+1) = 1 by omega]
    ring

theorem adj_am {k a : ℕ} (hk : 0 < k) (u : ℕ → ℕ)
    (hs : ∑ i ∈ Ioc 0 k, u i = k * a) : ∏ i ∈ Ioc 0 k, u i ≤ a ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hh := Real.geom_mean_le_arith_mean (Ioc 0 k) (fun _ ↦ 1) (fun i ↦ (u i : ℝ))
    (by intros; norm_num) (by simpa using hk') (fun _ _ ↦ Nat.cast_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,
    ← Nat.cast_sum,hs,Nat.cast_mul,mul_div_cancel_left₀ _ hk'.ne',← Nat.cast_prod] at hh
  have ht := pow_le_pow_left₀ (by positivity) hh k
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne'] at ht
  exact_mod_cast ht

theorem adj_upper (n : ℕ) {k : ℕ} (hk : 0 < k) :
    12 ^ k * (prodI n k) ^ 2 ≤ (adj n k) ^ k := by
  rw [← adjPair_prod]
  exact adj_am hk _ (adjPair_sum n hk)

theorem floorSq_eq (n : ℕ) {k : ℕ} (hk : 0 < k) :
    floorSq n k = 4 * (n + 1) * (n + k) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [floorSq,center,Nat.succ_sub_one,Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) 2)]
  rw [Nat.succ_eq_add_one]
  ring

theorem adjPair_bounds (n : ℕ) {k i : ℕ} (hi : i ∈ Ioc 0 k) :
    3 * floorSq n k ≤ adjPair n k i ∧ adjPair n k i ≤ 3 * floorSq n k + 3 * (k-1)^2 := by
  rw [mem_Ioc] at hi
  have hk : 0 < k := by omega
  have hh : 3 * floorSq n k + 3 * (k-1)^2 = 3 * center n k ^ 2 := by
    rw [← mul_add,floorSq,Nat.sub_add_cancel (Nat.pow_le_pow_left (by unfold center; omega) 2)]
  rw [hh,adjPair,floorSq_eq n hk]
  have he : n + (k + 1 - i) = n + 1 + (k-i) := by omega
  constructor
  · rw [he]
    have h := Nat.mul_le_mul_right (k-i) (show n+1 ≤ n+i by omega)
    have h' : i + (k-i) = k := by omega
    nlinarith only [h,congrArg (fun x ↦ (n+1) * x) h']
  · have h : center n k = (n+i) + (n+(k+1-i)) := by unfold center; omega
    rw [h]
    linarith only [four_mul_le_sq_add (n+i) (n+(k+1-i))]

/-- 在正区间 [B, B+D] 内同时对 u 和 2B+D−u 取算术平均。
配对积不小于 B(B+D)，两个平均值的积不大于 (2B+D)²/4。 -/
theorem adj_am_lower {k a B D : ℕ} (hk : 0 < k) (hb : 0 < B) (u : ℕ → ℕ)
    (hs : ∑ i ∈ Ioc 0 k, u i = k * a)
    (hu : ∀ i ∈ Ioc 0 k, B ≤ u i ∧ u i ≤ B + D) :
    (4 * a * B ^ 2) ^ k ≤ (4 * B ^ 2 + D ^ 2) ^ k * ∏ i ∈ Ioc 0 k, u i := by
  let v (i : ℕ) := 2 * B + D - u i
  let c := 2 * B + D - a
  have ha : a ≤ B + D := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← hs]
    simpa using sum_le_sum (s := Ioc 0 k) (fun i hi ↦ (hu i hi).2)
  have hc : 0 < c := by unfold c; omega
  have hac : a + c = 2 * B + D := by unfold c; omega
  have hv (i : ℕ) (hi : i ∈ Ioc 0 k) : u i + v i = 2 * B + D := by
    have := (hu i hi).2
    unfold v
    omega
  have hs' : ∑ i ∈ Ioc 0 k, v i = k * c := by
    apply Nat.add_left_cancel (n := k * a)
    rw [← hs,← sum_add_distrib,sum_congr rfl hv,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,
      ← hac,mul_add,hs,Nat.cast_id]
  have hprod : (B * (B+D)) ^ k ≤ (∏ i ∈ Ioc 0 k, u i) * c ^ k := by
    have h (i : ℕ) (hi : i ∈ Ioc 0 k) : B * (B + D) ≤ u i * v i := by
      have hv' : B ≤ v i := by have := hv i hi; have := (hu i hi).2; omega
      nlinarith only [Nat.mul_le_mul_left B (hv i hi).ge, (hu i hi).1, hv',
        mul_le_mul_of_nonneg_left (hu i hi).1 (by omega : 0 ≤ v i - B),
        Nat.sub_add_cancel hv']
    have hh := prod_le_prod h
    rw [prod_const,Nat.card_Ioc,Nat.sub_zero,prod_mul_distrib] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (adj_am hk v hs'))
  have hbound : 4 * a * B ^ 2 * c ≤ (4 * B ^ 2 + D ^ 2) * (B * (B + D)) := by
    have h := four_mul_le_sq_add a c
    rw [hac] at h
    nlinarith only [Nat.mul_le_mul_right (B^2) h,Nat.zero_le (D^3 * B)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hc : 0 < c ^ k)
  rw [← mul_pow,mul_assoc _ (∏ i ∈ Ioc 0 k, u i)]
  exact (Nat.pow_le_pow_left hbound k).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hprod)

theorem adj_lower_four (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (4 * adj n k * floorSq n k ^ 2) ^ k ≤
      (4 * floorSq n k ^ 2 + (k - 1) ^ 4) ^ k * 12 ^ k * (prodI n k) ^ 2 := by
  have hb : 0 < 3 * floorSq n k := by rw [floorSq_eq n hk]; positivity
  have hh := adj_am_lower (D := 3 * (k-1)^2) hk hb (adjPair n k)
    (adjPair_sum n hk) (fun _ hi ↦ adjPair_bounds _ hi)
  rw [show 4 * adj n k * (3 * floorSq n k) ^ 2 = 9 * (4 * adj n k * floorSq n k ^ 2) by ring,
    show 4 * (3 * floorSq n k) ^ 2 + (3 * (k-1)^2) ^ 2 =
      9 * (4 * floorSq n k ^ 2 + (k-1)^4) by ring,
    mul_pow,mul_pow 9,adjPair_prod,mul_assoc (9^k),← mul_assoc _ (12^k)] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

theorem adj_lower (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (adj n k * floorSq n k ^ 2) ^ k ≤
      (floorSq n k ^ 2 + (k - 1) ^ 4) ^ k * 12 ^ k * (prodI n k) ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ k)
  rw [← mul_pow,← mul_assoc 4,← mul_assoc (4 ^ k),← mul_assoc (4 ^ k),← mul_pow]
  exact (adj_lower_four n hk).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)))

end Erdos677.RatioGap
