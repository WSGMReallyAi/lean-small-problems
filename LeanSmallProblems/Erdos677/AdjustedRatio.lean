module

public import LeanSmallProblems.Erdos677.QuadraticMean

/-!
# 二次中心平均值给出的连续乘积比下界

一族正整数同时平移 r。将 x/(x+r) 在算术平均 T 处的切线不等式
写成自然数恒等式，再对各切线值应用算术几何平均不等式。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset

private lemma tangent (x T r : ℕ) :
    x * (T + r) ^ 2 + r * (Nat.dist x T) ^ 2 = (x + r) * (T ^ 2 + r * x) := by
  rcases le_total x T with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring

/-- 同时加上同一个非负量后，几何平均相对算术平均的比值不会减小。 -/
theorem shift_ratio {k T r : ℕ} {x y : ℕ → ℕ} (hk : 0 < k)
    (hx : ∀ i ∈ Ioc 0 k, 0 < x i) (hy : ∀ i ∈ Ioc 0 k, y i = x i + r)
    (ht : ∑ i ∈ Ioc 0 k, x i = k * T) :
    (T + r) ^ k * (∏ i ∈ Ioc 0 k, x i) ≤ T ^ k * (∏ i ∈ Ioc 0 k, y i) ∧
    (0 < r → (∃ i ∈ Ioc 0 k, x i ≠ T) →
      (T + r) ^ k * (∏ i ∈ Ioc 0 k, x i) < T ^ k * (∏ i ∈ Ioc 0 k, y i)) := by
  let a i := x i * (T + r) ^ 2
  let b i := y i * (T ^ 2 + r * x i)
  have hT : 0 < T := by
    have hh := sum_pos hx ⟨1,mem_Ioc.mpr ⟨Nat.zero_lt_one,hk⟩⟩
    rw [ht] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hsum : (∑ i ∈ Ioc 0 k, (T ^ 2 + r * x i)) = k * (T * (T + r)) := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero,← mul_sum,ht]
    ring
  have ha : (∏ i ∈ Ioc 0 k, a i) =
      (T + r) ^ k * ((T + r) ^ k * (∏ i ∈ Ioc 0 k, x i)) := by
    unfold a
    rw [prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero]
    rw [pow_two,mul_pow]
    ring
  have hb : (∏ i ∈ Ioc 0 k, b i) ≤ (T + r) ^ k * (T ^ k * (∏ i ∈ Ioc 0 k, y i)) := by
    unfold b
    rw [prod_mul_distrib]
    exact (Nat.mul_le_mul_left _ (adj_am hk (fun i ↦ T ^ 2 + r * x i) hsum)).trans_eq
      (by rw [mul_pow]; ring)
  have h (i) (hi : i ∈ Ioc 0 k) : a i + r * (Nat.dist (x i) T) ^ 2 = b i := by
    unfold a b
    rw [hy i hi,tangent]
  have hle (i) (hi : i ∈ Ioc 0 k) : a i ≤ b i := by rw [← h i hi]; omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (T + r) ^ k)
    rw [← ha]
    exact (prod_le_prod hle).trans hb
  intro hr hi
  obtain ⟨i,hi,hne⟩ := hi
  have hd : 0 < Nat.dist (x i) T := by unfold Nat.dist; omega
  have hlt : a i < b i := by
    rw [← h i hi]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (pow_pos hd _))
  apply Nat.lt_of_mul_lt_mul_left (a := (T + r) ^ k)
  rw [← ha]
  refine lt_of_lt_of_le (prod_lt_prod₀ ?_ hle ⟨i,hi,hlt⟩) hb
  exact fun j hj ↦ Nat.mul_pos (hx j hj) (by positivity)

variable {m n k : ℕ}

private lemma adj_comparison (hk : 0 < k) (hm : n ≤ m) :
    adj m k ^ k * prodI n k ^ 2 ≤ adj n k ^ k * prodI m k ^ 2 ∧
    (3 ≤ k → n < m → adj m k ^ k * prodI n k ^ 2 < adj n k ^ k * prodI m k ^ 2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hm
  let r := 12 * u * (m + n + k + 1)
  have hx (i) (hi : i ∈ Ioc 0 k) : 0 < adjPair n k i := by
    rw [mem_Ioc] at hi
    unfold adjPair
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hy (i) (hi : i ∈ Ioc 0 k) : adjPair m k i = adjPair n k i + r := by
    rw [mem_Ioc] at hi
    unfold adjPair r
    rw [hu]
    have hh : i + (k + 1 - i) = k + 1 := by omega
    linear_combination 12 * u * hh
  have ht : adj m k = adj n k + r := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [← adjPair_sum m hk,mul_add,← adjPair_sum n hk,sum_congr rfl hy,
      sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have hh := shift_ratio hk hx hy (adjPair_sum n hk)
  rw [← ht,adjPair_prod,adjPair_prod,mul_left_comm (adj m k ^ k),
    mul_left_comm (adj n k ^ k)] at hh
  refine ⟨Nat.le_of_mul_le_mul_left hh.1 (by positivity),?_⟩
  intro hk' hnm
  have hr : 0 < r := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 12 ^ k)
  apply hh.2 hr
  have hne : adjPair n k 1 < adjPair n k 2 := by
    unfold adjPair
    zify [show 1 ≤ k + 1 by omega,show 2 ≤ k + 1 by omega]
    linarith only [hk']
  by_cases h : adjPair n k 1 = adj n k
  · exact ⟨2,mem_Ioc.mpr (by omega),by omega⟩
  · exact ⟨1,mem_Ioc.mpr (by omega),h⟩

theorem adj_ratio (hk : 0 < k) (hm : n ≤ m) :
    adj m k ^ k * prodI n k ^ 2 ≤ adj n k ^ k * prodI m k ^ 2 :=
  (adj_comparison hk hm).1

theorem adj_ratio_strict (hk : 3 ≤ k) (hm : n < m) :
    adj m k ^ k * prodI n k ^ 2 < adj n k ^ k * prodI m k ^ 2 :=
  (adj_comparison (by omega : 0 < k) hm.le).2 hk hm

end Erdos677.RatioGap
