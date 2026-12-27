module

public import LeanSmallProblems.Erdos677.RayTangent

/-!
# 共同误差下的任意删项、混合乘积和整除读取

指标取出现位置，所以允许同一成员多次出现。每个增量由同一个差控制，
无需在连乘中分别四舍五入，也无需假定乘积的次数固定。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {ι : Type*} {I : Finset ι} {a b : ℝ} {f g : ι → ℝ}

/-- 非负乘积的有限增量由相同次数的幂差控制。 -/
theorem product_increment (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ a)
    (hg : ∀ i ∈ I, f i ≤ g i ∧ g i - f i ≤ b - a) :
    (∏ i ∈ I, g i) - (∏ i ∈ I, f i) ≤ b ^ I.card - a ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [forall_mem_insert] at hf hg
    have hu : (∏ j ∈ I, g j) ≤ b ^ I.card := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun j hj ↦ (hf.2 j hj).1.trans (hg.2 j hj).1) ?_
      intro j hj
      linarith only [(hf.2 j hj).2, (hg.2 j hj).2]
    have h₁ := mul_le_mul (hg.1.2) hu
      (prod_nonneg fun j hj ↦ (hf.2 j hj).1.trans (hg.2 j hj).1) (sub_nonneg.mpr hab)
    have h₂ := mul_le_mul_of_nonneg_left (ih hf.2 hg.2) hf.1.1
    have h₃ := mul_le_mul_of_nonneg_right hf.1.2
      (sub_nonneg.mpr (pow_le_pow_left₀ ha hab I.card))
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ,pow_succ]
    linarith only [h₁, h₂, h₃]

/-- 把幂差精度转给任意混选的正整数因子，并对每一个整除模数给出同一个开区间判据。 -/
theorem mixed_product_read {f : ι → ℕ} {δ : ℝ}
    (hi : I.Nonempty) (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ i ∈ I, 0 < f i ∧ (f i : ℝ) ≤ a)
    (hg : ∀ i ∈ I, (f i : ℝ) < g i ∧ g i - f i ≤ b - a)
    (he : b ^ I.card - a ^ I.card < δ) (hd : δ ≤ 1) :
    ⌊∏ i ∈ I, g i⌋₊ = (∏ i ∈ I, f i) ∧
    ∀ N : ℤ, N ∣ ((∏ i ∈ I, f i : ℕ) : ℤ) ↔
      ∃ t : ℤ, 0 < (∏ i ∈ I, g i) - (N : ℝ) * t ∧
        (∏ i ∈ I, g i) - (N : ℝ) * t < δ := by
  have h0 : ∀ i ∈ I, 0 < (f i : ℝ) := fun i hi ↦ by exact_mod_cast (hf i hi).1
  have hl : (∏ i ∈ I, (f i : ℝ)) < ∏ i ∈ I, g i :=
    prod_lt_prod_of_nonempty₀ h0 (fun i hi ↦ (hg i hi).1) hi
  have hu := (product_increment (I := I) (f := fun i ↦ (f i : ℝ)) (g := g)
    ha hab (fun i hi ↦ ⟨(h0 i hi).le,(hf i hi).2⟩)
    (fun i hi ↦ ⟨(hg i hi).1.le,(hg i hi).2⟩)).trans_lt he
  rw [← Nat.cast_prod] at hl hu
  constructor
  · rw [Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl.le)]
    exact ⟨hl.le, by linarith only [hu,hd]⟩
  · intro N
    constructor
    · rintro ⟨t,ht⟩
      have hx : (↑(∏ i ∈ I, f i : ℕ) : ℝ) = (N : ℝ) * t := by exact_mod_cast ht
      exact ⟨t, by rw [← hx]; exact sub_pos.mpr hl, by rwa [← hx]⟩
    · rintro ⟨t,ht,ht'⟩
      refine ⟨t, ?_⟩
      rcases lt_trichotomy (↑(∏ i ∈ I, f i : ℕ) : ℤ) (N * t) with h | h | h
      · have hx : (↑(∏ i ∈ I, f i : ℕ) : ℝ) + 1 ≤ (N : ℝ) * t := by
          exact_mod_cast Int.add_one_le_of_lt h
        linarith only [ht, hx, hu, hd]
      · exact h
      · have hx : (N : ℝ) * t + 1 ≤ (↑(∏ i ∈ I, f i : ℕ) : ℝ) := by
          exact_mod_cast Int.add_one_le_of_lt h
        linarith only [ht', hx, hl, hd]

end Erdos677.Ray
