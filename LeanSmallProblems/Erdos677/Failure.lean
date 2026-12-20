module

public import LeanSmallProblems.Erdos677.Regions

/-!
# Erdős 677 未通过同余的格子形成完美匹配

通过全局大小和系数顺序两项必要条件且高度足够时，
只剩两种可能：所有格子都通过，或者失败格子中存在完美匹配。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period
open scoped Nat

def tall (m k : ℕ) :=
  (k - 1)! * (Nat.lcmUpto k) ^ 3 * (m + k) ^ (k - 1) ≤ prodI m k

def passes (m n k i j : ℕ) : Prop :=
  (coef n m k : ℤ) * (point m n k (i,j)).1 ≡
    coef m n k * (point m n k (i,j)).2 [ZMOD (packet m n k (i,j) : ℤ)]

private lemma outside_rectangle {m n k : ℕ} {A B : Finset ℕ}
    (hk : 0 < k) (hm : n + k ≤ m) (ha : A ⊆ Ioc 0 k) (hb : B ⊆ Ioc 0 k)
    (h : #B < #A) :
    Overlap.mass m n k (grid k \ (A ×ˢ (Ioc 0 k \ B))) ≤ (m + k) ^ (k - 1) := by
  let C := Ioc 0 k \ A
  let u := ∏ i ∈ C, (m + i)
  let v := ∏ j ∈ B, (n + j)
  have hu : 0 < u := prod_pos fun i hi ↦ by
    have := (mem_Ioc.mp (mem_sdiff.mp hi).1).1
    omega
  have hv : 0 < v := prod_pos fun j hj ↦ by
    have := (mem_Ioc.mp (hb hj)).1
    omega
  have hd : Overlap.mass m n k (grid k \ (A ×ˢ (Ioc 0 k \ B))) ∣ u * v := by
    apply product_dvd le_rfl sdiff_subset
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz₁
    by_cases h₁ : z.1 ∈ A
    · have ht : z.2 ∈ B := by
        by_contra hn
        exact hz₂ (mem_product.mpr ⟨h₁,mem_sdiff.mpr ⟨hj,hn⟩⟩)
      have hy : n + z.2 ∣ v := dvd_prod_of_mem (fun j ↦ n + j) ht
      exact (packet_dvd _ _ _ _).trans ((Nat.gcd_dvd_right _ _).trans (dvd_mul_of_dvd_right hy _))
    · have hx : m + z.1 ∣ u := dvd_prod_of_mem (fun i ↦ m + i) (mem_sdiff.mpr ⟨hi,h₁⟩)
      exact (packet_dvd _ _ _ _).trans ((Nat.gcd_dvd_left _ _).trans (dvd_mul_of_dvd_left hx _))
  have h₁ : u ≤ (m + k) ^ #C :=
    prod_le_pow_card _ _ _ fun i hi ↦ Nat.add_le_add_left (mem_Ioc.mp (mem_sdiff.mp hi).1).2 _
  have h₂ : v ≤ (m + k) ^ #B := by
    apply prod_le_pow_card
    intro j hj
    have := (mem_Ioc.mp (hb hj)).2
    omega
  have ht : #C = k - #A := by unfold C; rw [card_sdiff_of_subset ha]; simp
  have ht' : #A ≤ k := by simpa using card_le_card ha
  apply ((Nat.le_of_dvd (Nat.mul_pos hu hv) hd).trans (Nat.mul_le_mul h₁ h₂)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- 保留任意行数与列数之和大于 k 的矩形。B 是未选的列。 -/
theorem rectangle_iff {m n k : ℕ} {A B : Finset ℕ}
    (hk : 0 < k) (hm : n + k ≤ m) (ha : A ⊆ Ioc 0 k) (hb : B ⊆ Ioc 0 k)
    (h : #B < #A) (ht : tall m k) :
    lcmInterval m k = lcmInterval n k ↔ large m n k ∧ coef n m k < coef m n k ∧
      fits m n k (A ×ˢ (Ioc 0 k \ B)) (coef n m k) (coef m n k) :=
  region_test (product_subset_product ha sdiff_subset) hk hm
    (outside_rectangle hk hm ha hb h) ht

theorem failures {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (ht : tall m k)
    (hl : large m n k) (ho : coef n m k < coef m n k)
    (hne : lcmInterval m k ≠ lcmInterval n k) :
    ∃ f : ↥(Ioc 0 k) → ℕ, Function.Injective f ∧
      ∀ i, f i ∈ Ioc 0 k ∧ ¬ passes m n k i (f i) := by
  classical
  let t (i : ↥(Ioc 0 k)) := (Ioc 0 k).filter fun j ↦ ¬ passes m n k i j
  suffices h : ∀ W : Finset ↥(Ioc 0 k), #W ≤ #(W.biUnion t) by
    obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp h
    exact ⟨f,hf,fun i ↦ mem_filter.mp (hf' i)⟩
  intro W
  by_contra! h
  let A := W.image Subtype.val
  let B := W.biUnion t
  have ha : A ⊆ Ioc 0 k := by
    intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    exact z.property
  have hb : B ⊆ Ioc 0 k := by
    intro j hj
    obtain ⟨i,_,ht'⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp ht').1
  have hc : #B < #A := by
    unfold A
    rw [card_image_of_injective _ Subtype.val_injective]
    exact h
  apply hne
  apply (rectangle_iff hk hm ha hb hc ht).mpr
  refine ⟨hl,ho,?_⟩
  rintro ⟨i,j⟩ hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  obtain ⟨u,hu,he⟩ := mem_image.mp hi
  change u.val = i at he
  subst i
  change passes m n k u.val j
  by_contra hn
  exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr
    ⟨u,hu,mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hn⟩⟩)

end Erdos677.Signal
