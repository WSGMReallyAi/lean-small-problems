module

public import LeanSmallProblems.Erdos677.QuotientGap

/-!
# 全表余量乘积与最小公倍数之差

同一乘积在两个平移量处展开，一阶项严格消去。
递推所得二阶商是自然数，等式保留整个误差。
-/

@[expose] public section
namespace Erdos677.GapExpansion
open Finset Period QuotientSquare

variable {x d k A B D : ℕ}

def total (x d k A B : ℕ) := ∏ i ∈ range k, gap A B d (x + 1 + i)

lemma expand (f : ℕ → ℕ) (hB : B = A + D) (d k : ℕ) :
    ∃ S T : ℕ,
      (∏ i ∈ range k, (f i + A * d)) = (∏ i ∈ range k, f i) + A * d * S ∧
      (∏ i ∈ range k, (f i + B * d)) = (∏ i ∈ range k, f i) + B * d * (S + D * d * T) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S, T, h₁, h₂⟩ := ih
    refine ⟨(∏ i ∈ range k, f i) + (f k + A * d) * S, S + (f k + B * d) * T, ?_, ?_⟩
    · rw [prod_range_succ, prod_range_succ, h₁]
      ring
    rw [prod_range_succ, prod_range_succ, h₂, hB]
    ring

lemma difference (hk : 0 < k) (hB : B = A + D) (hD : 0 < D)
    (hp : A * (x + 1 + d) ≤ B * (x + 1)) :
    ∃ T : ℕ, total x d k A B + D ^ (k - 1) * (A * prodI (x + d) k) =
      A * B * d ^ 2 * T + D ^ (k - 1) * (B * prodI x k) := by
  let f (i : ℕ) := gap A B d (x + 1 + i)
  have hs (i : ℕ) : f i + A * (x + 1 + i + d) = B * (x + 1 + i) := by
    unfold f gap
    apply Nat.sub_add_cancel
    rw [hB] at hp ⊢
    nlinarith only [hp, Nat.zero_le (D * i)]
  have h₁ : (∏ i ∈ range k, (f i + A * d)) = D ^ k * prodI x k := by
    rw [← prod_Ioc_eq_prodI, prod_Ioc_eq_prod_range,
      show D ^ k = ∏ _i ∈ range k, D by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have he := hs i
    rw [hB] at he
    nlinarith only [he]
  have h₂ : (∏ i ∈ range k, (f i + B * d)) = D ^ k * prodI (x + d) k := by
    rw [← prod_Ioc_eq_prodI, prod_Ioc_eq_prod_range,
      show D ^ k = ∏ _i ∈ range k, D by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have he := hs i
    rw [hB] at he ⊢
    nlinarith only [he]
  obtain ⟨S, T, ha, hb⟩ := expand f hB d k
  rw [h₁, ← Nat.sub_add_cancel hk, pow_succ, Nat.sub_add_cancel hk] at ha
  rw [h₂, ← Nat.sub_add_cancel hk, pow_succ, Nat.sub_add_cancel hk] at hb
  refine ⟨T, Nat.eq_of_mul_eq_mul_left hD ?_⟩
  change D * ((∏ i ∈ range k, f i) + _) = _
  rw [hB] at hb ⊢
  nlinarith only [congrArg ((A + D) * ·) ha, congrArg (A * ·) hb]

theorem collision (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (x + d) k * A = prodI x k * B) :
    A * B * d ^ 2 ∣ total x d k A B := by
  have hp := QuotientGap.increase hk hd ha he (mem_Ioc.mpr (by omega : x < x + 1 ∧ x + 1 ≤ x + k))
  obtain ⟨T, ht⟩ := difference (by omega : 0 < k) (show B = A + (B - A) by omega)
    (by omega) hp.le
  rw [mul_comm A (prodI _ _), he, mul_comm B (prodI _ _)] at ht
  exact ⟨T, Nat.add_right_cancel ht⟩

def weight (x d k : ℕ) :=
  (coef (x + d) x k - coef x (x + d) k) ^ (k - 1) * (loss x k).gcd (loss (x + d) k)

lemma balance (hk : 0 < k) (hA : A = coef x (x + d) k) (hB : B = coef (x + d) x k)
    (hab : A < B) (hp : A * (x + 1 + d) ≤ B * (x + 1)) :
    ∃ T : ℕ, total x d k A B + A * B * (weight x d k * lcmInterval (x + d) k) =
      A * B * d ^ 2 * T + A * B * (weight x d k * lcmInterval x k) := by
  let g := (loss x k).gcd (loss (x + d) k)
  have ha : g * A = loss x k := by
    rw [hA]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * B = loss (x + d) k := by
    rw [hB, coef, Nat.gcd_comm (loss (x + d) k)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  obtain ⟨T, ht⟩ := difference hk (show B = A + (B - A) by omega) (by omega) hp
  rw [← recover, ← recover, ← ha, ← hb] at ht
  refine ⟨T, ?_⟩
  unfold weight
  rw [← hA, ← hB]
  unfold g at ht
  linear_combination ht

theorem precision (hk : 0 < k) (hA : A = coef x (x + d) k) (hB : B = coef (x + d) x k)
    (hab : A < B) (hp : A * (x + 1 + d) ≤ B * (x + 1)) :
    A * B * d ^ 2 ∣ total x d k A B ↔
      weight x d k * lcmInterval (x + d) k ≡ weight x d k * lcmInterval x k [MOD d ^ 2] := by
  obtain ⟨T, ht⟩ := balance hk hA hB hab hp
  have h₀ : A * B * d ^ 2 * T ≡ 0 [MOD A * B * d ^ 2] := (dvd_mul_right _ _).modEq_zero_nat
  have hh : total x d k A B + A * B * (weight x d k * lcmInterval (x + d) k) ≡
      A * B * d ^ 2 * T + A * B * (weight x d k * lcmInterval x k) [MOD A * B * d ^ 2] := by
    rw [ht]
  have h₁ : A * B ≠ 0 := by rw [hA, hB]; exact (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _)).ne'
  constructor
  · intro hf
    exact Nat.ModEq.mul_left_cancel' h₁
      (Nat.ModEq.add_left_cancel (hf.modEq_zero_nat.trans h₀.symm) hh)
  intro hm
  exact Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.add_right_cancel (hm.mul_left' (A * B)) hh).trans h₀)

end Erdos677.GapExpansion
