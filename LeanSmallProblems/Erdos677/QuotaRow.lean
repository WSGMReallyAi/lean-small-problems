module

public import LeanSmallProblems.Erdos677.QuotaMask
public import LeanSmallProblems.Erdos677.QuotaGap

/-!
# 一整行足以在全表大小范围内固定起点
-/

@[expose] public section
namespace Erdos677.QuotaRow
open Finset QuotaBand QuotaGap Packets

variable {k B L : ℕ} {m : Cell → ℕ}

def row (k i : ℕ) := ({i} : Finset ℕ) ×ˢ Ioc 0 k

lemma subset {i : ℕ} (hi : i ∈ Ioc 0 k) : row k i ⊆ grid k := by
  intro z hz
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  exact mem_product.mpr ⟨(mem_singleton.mp h1).symm ▸ hi,h2⟩

lemma budget (hk : 0 < k) (hl : k ≤ L) :
    (k - 1).factorial * L ≤ L ^ k := by
  calc
    _ ≤ L ^ (k - 1) * L := Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left ((Nat.sub_le k 1).trans hl) _))
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]

theorem largest (hk : 0 < k) (hl : k ≤ L) (m : Cell → ℕ) :
    ∃ i ∈ Ioc 0 k, ∀ B : ℕ, B ^ k ≤ (k - 1).factorial * period L m (grid k) →
      B ≤ period L m (row k i) := by
  have hs : (Ioc 0 k).Nonempty := ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image (Ioc 0 k) (fun i => period L m (row k i)) hs
  refine ⟨i,hi,fun B hb => ?_⟩
  have hc : (Ioc 0 k).card = k := by simp
  have he : ∏ i ∈ Ioc 0 k, period L m (row k i) = L ^ k * ∏ z ∈ grid k, m z := by
    simp only [period,row,grid,prod_product,prod_singleton,prod_mul_distrib,prod_const,hc]
  have hp := prod_le_pow_card _ _ _ hm
  rw [he,hc] at hp
  unfold period at hb
  rw [← mul_assoc] at hb
  have hu := hb.trans ((Nat.mul_le_mul_right _ (budget hk hl)).trans hp)
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h hk.ne').not_ge hu

theorem fixed (hk : 0 < k) (hl : k ≤ L) (hv : Valid L m (grid k)) :
    ∃ i ∈ Ioc 0 k, ∀ B X l : ℕ, B ^ k ≤ (k - 1).factorial * period L m (grid k) →
      (attainable L l m Prod.fst (grid k) X B ↔
        ∀ z ∈ grid k, attainable L l m Prod.fst (insert z (row k i)) X B) := by
  obtain ⟨i,hi,hb⟩ := largest hk hl m
  have h : k ∈ Ioc 0 k := mem_Ioc.mpr ⟨hk,le_refl k⟩
  refine ⟨i,hi,fun B X l he => ?_⟩
  exact QuotaMask.glue (hv.subset (subset hi)) (subset hi) (hb B he)
    ⟨(k,k),mem_product.mpr ⟨h,h⟩⟩

lemma small_start {x d G : ℕ} (h : prodI (x + d) k ≤ (k - 1).factorial * G) :
    (x + d + 1) ^ k ≤ (k - 1).factorial * G := by
  rw [← prod_Ioc_eq_prodI] at h
  have he : (Ioc (x + d) (x + d+k)).card = k := by simp
  apply le_trans _ h
  calc
    _ = ∏ _i ∈ Ioc (x + d) (x + d+k), (x + d + 1) := by rw [prod_const,he]
    _ ≤ _ := prod_le_prod fun i hi => (mem_Ioc.mp hi).1

end Erdos677.QuotaRow
