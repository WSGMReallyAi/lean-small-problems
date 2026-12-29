module

public import LeanSmallProblems.Erdos677.PayGraph

/-!
# 允许任意多格合力时不可省略的格子

若两段最小公倍数相等，保留公共低层后，一个格子的两个端点能同时得到
覆盖，当且仅当所有同行或同列的高层格都在供给集合中。供给可按格改变。
-/

@[expose] public section
namespace Erdos677.PayForce
open Finset Packets Overlap MatrixLaw PayGraph

abbrev Cell := ℕ × ℕ

def touches (z w : Cell) := w.1 = z.1 ∨ w.2 = z.2

def fits (x y k : ℕ) (z : Cell) (T : Finset Cell) :=
  x + z.1 ∣ supply x y k T ∧ y + z.2 ∣ supply x y k T

variable {x y k : ℕ} {z w : Cell} {S T : Finset Cell}

lemma units (x y : ℕ) (hs : S ⊆ grid k) :
    mass x y k (S \ T) = 1 ↔ ∀ w ∈ S, 1 < packet x y k w → w ∈ T := by
  constructor
  · intro he w hw hp
    by_contra hn
    have h : packet x y k w ∣ mass x y k (S \ T) := dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hw,hn⟩)
    rw [he] at h
    exact hp.ne' (Nat.eq_one_of_dvd_one h)
  intro h
  apply prod_eq_one
  intro w hw
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  have := packet_pos x y k (hs hw)
  exact le_antisymm (le_of_not_gt (fun ht => hn (h w hw ht))) this

theorem both (hz : z ∈ grid k) (ht : T ⊆ grid k) :
    fits x y k z T ↔
      (x + z.1 ∣ lcmInterval y k ∧ y + z.2 ∣ lcmInterval x k) ∧
      ∀ w ∈ grid k, touches z w → 1 < packet x y k w → w ∈ T := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hi' := singleton_subset_iff.mpr hi
  have hj' := singleton_subset_iff.mpr hj
  have hr := rows x y hi' ht
  have hc := columns x y hj' ht
  simp only [block,lcm_singleton,normalize_eq] at hr hc
  have mul (a b : ℕ) : a * b = 1 ↔ a = 1 ∧ b = 1 :=
    ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
      by rintro ⟨rfl,rfl⟩; rfl⟩
  rw [fits,← MirrorCost.one (positive x y ht),← MirrorCost.one (positive x y ht),hr,hc,
    mul,mul,MirrorCost.one (lcmInterval_pos _ _),
    MirrorCost.one (lcmInterval_pos _ _),
    units x y (product_subset_product hi' (Subset.refl _)),
    units x y (product_subset_product (Subset.refl _) hj')]
  simp only [grid,mem_product,mem_singleton,touches]
  constructor
  · rintro ⟨⟨ha,hr'⟩,hb,hc'⟩
    refine ⟨⟨ha,hb⟩,?_⟩
    rintro w ⟨hw,hw'⟩ (h|h)
    · exact hr' w ⟨h,hw'⟩
    exact hc' w ⟨hw,h⟩
  rintro ⟨⟨ha,hb⟩,h⟩
  refine ⟨⟨ha,?_⟩,hb,?_⟩
  · rintro w ⟨he,hw⟩
    exact h w ⟨he.symm ▸ hi,hw⟩ (Or.inl he)
  rintro w ⟨hw,he⟩
  exact h w ⟨hw,he.symm ▸ hj⟩ (Or.inr he)

theorem exact (he : lcmInterval x k = lcmInterval y k) (hz : z ∈ grid k)
    (ht : T ⊆ grid k) :
    fits x y k z T ↔ ∀ w ∈ grid k, touches z w → 1 < packet x y k w → w ∈ T := by
  rw [both hz ht,and_iff_right_iff_imp]
  intro _
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  rw [mem_Ioc] at hi hj
  constructor
  · rw [← he]
    exact dvd_lcmInterval (by omega) (by omega)
  rw [he]
  exact dvd_lcmInterval (by omega) (by omega)

theorem reciprocal {F : Cell → Finset Cell} (hs : ∀ z ∈ grid k, F z ⊆ grid k)
    (hf : ∀ z ∈ grid k, fits x y k z (F z))
    (hz : z ∈ grid k) (hw : w ∈ grid k) (ht : touches z w)
    (ha : 1 < packet x y k z) (hb : 1 < packet x y k w) :
    w ∈ F z ∧ z ∈ F w := by
  have hu : touches w z := ht.imp Eq.symm Eq.symm
  exact ⟨((both hz (hs z hz)).mp (hf z hz)).2 _ hw ht hb,
    ((both hw (hs w hw)).mp (hf w hw)).2 _ hz hu ha⟩

/-- 高层格分为任意多个组，供给只能来自本组。 -/
theorem colors {α : Type*} [DecidableEq α] (color : Cell → α)
    (he : lcmInterval x k = lcmInterval y k) :
    (∀ z ∈ grid k, 1 < packet x y k z →
      fits x y k z ((grid k).filter fun w => color w = color z)) ↔
    ∀ z ∈ grid k, ∀ w ∈ grid k, 1 < packet x y k z → 1 < packet x y k w →
      touches z w → color w = color z := by
  constructor
  · intro h z hz w hw ha hb ht
    have hf := (exact he hz (filter_subset _ _)).mp (h z hz ha)
    exact (mem_filter.mp (hf w hw ht hb)).2
  intro h z hz ha
  apply (exact he hz (filter_subset _ _)).mpr
  intro w hw ht hb
  exact mem_filter.mpr ⟨hw,h z hz w hw ha hb ht⟩

end Erdos677.PayForce
