module

public import LeanSmallProblems.Erdos677.JointSieve

/-!
# 同时避免任意有限族线性式上的全部额外共同素因子

固定初始同余类，只筛与步长互素的大素数。上界不依赖第二坐标的平移量。
-/

@[expose] public section
namespace Erdos677.JointAvoid
open Finset JointSieve
variable {P Q S M p : ℕ} {a b : ℤ}

def low (P Q S : ℕ) (a b : ℤ) :=
  ((Ioc P S).filter (fun p ↦ p.Coprime Q)).biUnion
    fun p ↦ hit Q S p a ×ˢ hit Q S p b

def high (Q S : ℕ) (a b : ℤ) :=
  (range S).biUnion fun i : ℕ ↦ ({i} : Finset ℕ) ×ˢ badRow S Q (a + (Q : ℤ) * i) b

def budget (P S M : ℕ) := (∑ d ∈ Ioc P S, (S / d + 1) ^ 2) + S * (Nat.log S M + 1)

theorem low_count (P Q S : ℕ) (a b : ℤ) :
    (low P Q S a b).card ≤ ∑ d ∈ Ioc P S, (S / d + 1) ^ 2 := by
  refine card_biUnion_le.trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p ↦ p.Coprime Q) _) (by intros; omega)))
  apply sum_le_sum
  intro p hp
  have hc := (mem_filter.mp hp).2
  rw [card_product, sq]
  exact Nat.mul_le_mul (count hc _ _) (count hc _ _)

theorem high_count (hq : 0 < Q) (hs : 1 < S)
    (hm : ∀ i : ℕ, i < S → (a + (Q : ℤ) * i).natAbs ≤ M) (b : ℤ) :
    (high Q S a b).card ≤ S * (Nat.log S M + 1) := by
  let A (i : ℕ) := a + (Q : ℤ) * i
  have hc : #{i ∈ range S | A i = 0} ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hij := mul_left_cancel₀ (by positivity : (Q : ℤ) ≠ 0) (add_left_cancel he)
    exact_mod_cast hij
  refine card_biUnion_le.trans (le_trans
    (b := ∑ i ∈ range S, (Nat.log S M + (if A i = 0 then 1 else 0) * S)) ?_ ?_)
  · refine sum_le_sum ?_
    intro i hi
    rw [card_product, card_singleton, one_mul]
    change (badRow S Q (A i) b).card ≤ _
    by_cases h : A i = 0
    · simp [badRow, h]
    · rw [ite_eq_right h, zero_mul, add_zero]
      exact badRow_count hs h (hm i (mem_range.mp hi)) Q b
  · rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← Finset.sum_mul,
      ← card_filter, mul_add, mul_one]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right S hc).trans (by simp)) _

theorem forbidden (hP : P < p) (hp : p.Prime) (hc : p.Coprime Q) {i j : ℕ}
    (hi : i < S) (hj : j < S)
    (ha : (p : ℤ) ∣ a + (Q : ℤ) * i) (hb : (p : ℤ) ∣ b + (Q : ℤ) * j) :
    (i,j) ∈ low P Q S a b ∪ high Q S a b := by
  rcases le_or_gt p S with h|h
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hP,h⟩,hc⟩,mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr hi,ha⟩,mem_filter.mpr ⟨mem_range.mpr hj,hb⟩⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi, mem_product.mpr
        ⟨mem_singleton_self _,badRow_mem h hp hc hj ha hb⟩⟩)

/-- 方框中的同一对坐标，适用于整个平移族和所有允许的素数。 -/
theorem simultaneous {ι : Type*} (T : Finset ι) (A B : ι → ℤ)
    (hq : 0 < Q) (hs : 1 < S)
    (hm : ∀ z ∈ T, ∀ i : ℕ, i < S → (A z + (Q : ℤ) * i).natAbs ≤ M)
    (hc : T.card * budget P S M < S * S) :
    ∃ i < S, ∃ j < S, ∀ z ∈ T, ∀ p : ℕ, P < p → p.Prime → p.Coprime Q →
      ¬((p : ℤ) ∣ A z + (Q : ℤ) * i ∧ (p : ℤ) ∣ B z + (Q : ℤ) * j) := by
  let U (z : ι) := low P Q S (A z) (B z) ∪ high Q S (A z) (B z)
  have hbad : (T.biUnion U).card ≤ T.card * budget P S M := by
    apply card_biUnion_le_card_mul
    intro z hz
    exact (card_union_le _ _).trans (Nat.add_le_add
      (low_count _ _ _ _ _) (high_count hq hs (hm z hz) _))
  have hns : ¬(range S ×ˢ range S) ⊆ T.biUnion U := by
    intro h
    have hx := (card_le_card h).trans_lt (hbad.trans_lt hc)
    simp at hx
  obtain ⟨⟨i,j⟩,hij,hone⟩ := not_subset.mp hns
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  refine ⟨i,mem_range.mp hi,j,mem_range.mp hj,?_⟩
  rintro z hz p hP hp hd ⟨ha,hb⟩
  exact hone (mem_biUnion.mpr ⟨z,hz,forbidden hP hp hd
    (mem_range.mp hi) (mem_range.mp hj) ha hb⟩)

end Erdos677.JointAvoid
