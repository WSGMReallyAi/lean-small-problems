module

public import Mathlib

/-!
# 自然数上两种等价的有限过程

单调、扩张且固定零的函数有一个向下的伴随。同步问题可输出最小
与最大正不动点，或覆盖整个初段的证书。两个过程均至多需要 d 步。
-/

@[expose] public section
namespace Erdos677.EscapeAdjoint
open Finset Function
variable {F : ℕ → ℕ} {a b t d : ℕ}

def back (F : ℕ → ℕ) (b : ℕ) := ((Iic b).filter fun i => F i ≤ b).sup id

theorem contract (F : ℕ → ℕ) (b : ℕ) : back F b ≤ b := by
  unfold back
  exact Finset.sup_le fun i hi => mem_Iic.mp (mem_filter.mp hi).1

theorem adjunction (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) :
    F a ≤ b ↔ a ≤ back F b := by
  let S := (Iic b).filter fun i => F i ≤ b
  have h₀ : 0 ∈ S := mem_filter.mpr ⟨mem_Iic.mpr (Nat.zero_le _),by simp [hz]⟩
  constructor
  · intro h
    have h₁ : a ∈ S := mem_filter.mpr ⟨mem_Iic.mpr ((he a).trans h),h⟩
    exact Finset.le_sup (f := id) h₁
  · intro h
    obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_sup S ⟨_,h₀⟩ id
    change a ≤ S.sup id at h
    rw [hi'] at h
    exact (hm h).trans (mem_filter.mp hi).2

theorem dual_mono (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) :
    Monotone (back F) := by
  intro a b hab
  rw [← adjunction hm he hz]
  exact ((adjunction hm he hz).mpr le_rfl).trans hab

theorem dual_fixed (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) :
    back F t = t ↔ F t = t := by
  exact ⟨fun h => le_antisymm ((adjunction hm he hz).mpr h.ge) (he t),
    fun h => le_antisymm (contract F t) ((adjunction hm he hz).mp h.le)⟩

theorem dual_iterate (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) (r : ℕ) :
    F^[r] a ≤ b ↔ a ≤ (back F)^[r] b := by
  induction r generalizing a b with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply,ih,adjunction hm he hz,iterate_succ_apply']

theorem down_bound {G : ℕ → ℕ} (hc : ∀ i, G i ≤ i) (i r : ℕ) :
    G (G^[r] i) = G^[r] i ∨ G^[r] i + r ≤ i := by
  induction r with
  | zero => right; simp
  | succ r ih =>
    rw [iterate_succ_apply']
    by_cases h : G (G^[r] i) = G^[r] i
    · left; rw [h,h]
    · have hlt := lt_of_le_of_ne (hc _) h
      right
      have := ih.resolve_left h
      omega

theorem up_bound (he : ∀ i, i ≤ F i) (i r : ℕ) :
    F (F^[r] i) = F^[r] i ∨ i + r ≤ F^[r] i := by
  induction r with
  | zero => right; simp
  | succ r ih =>
    rw [iterate_succ_apply']
    by_cases h : F (F^[r] i) = F^[r] i
    · left; rw [h,h]
    · have hlt := lt_of_le_of_ne (he _) (Ne.symm h)
      right
      have := ih.resolve_left h
      omega

theorem greatest (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) (d : ℕ) :
    IsGreatest {i | i ≤ d ∧ F i = i} ((back F)^[d] d) := by
  have hs : back F ((back F)^[d] d) = (back F)^[d] d := by
    rcases down_bound (contract F) d d with h|h
    · exact h
    · have := contract F ((back F)^[d] d)
      omega
  have hb : (back F)^[d] d ≤ d := by
    have h (j : ℕ) : (back F)^[j] d ≤ d := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => rw [iterate_succ_apply']; exact (contract _ _).trans ih
    exact h d
  refine ⟨⟨hb,(dual_fixed hm he hz).mp hs⟩,?_⟩
  rintro i ⟨hi,hf⟩
  rw [← dual_iterate hm he hz,iterate_fixed hf]
  exact hi

theorem least_or_escape (hm : Monotone F) (he : ∀ i, i ≤ F i) (d : ℕ) :
    d < F^[d] 1 ∨ IsLeast {i | 0 < i ∧ i ≤ d ∧ F i = i} (F^[d] 1) := by
  rcases lt_or_ge d (F^[d] 1) with h|h
  · exact .inl h
  have h₁ : 1 ≤ F^[d] 1 := by
    have hh (r : ℕ) : 1 ≤ F^[r] 1 := by
      induction r with
      | zero => exact le_rfl
      | succ r ih => rw [iterate_succ_apply']; exact ih.trans (he _)
    exact hh d
  have hf := (up_bound he 1 d).resolve_right (by omega)
  refine .inr ⟨⟨h₁,h,hf⟩,?_⟩
  rintro i ⟨hi,_,hi'⟩
  exact (hm.iterate d (show 1 ≤ i from hi)).trans_eq (iterate_fixed hi' d)

theorem collapse (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) (d : ℕ) :
    (back F)^[d] d = 0 ↔ ∀ i, 0 < i → i ≤ d → F i ≠ i := by
  have hg := greatest hm he hz d
  constructor
  · intro h i hi hid hf
    exact hi.not_ge (h ▸ hg.2 (show i ∈ {i | i ≤ d ∧ F i = i} from ⟨hid,hf⟩))
  · intro h
    exact Nat.eq_zero_of_not_pos fun hh => h _ hh hg.1.1 hg.1.2

theorem escape (hm : Monotone F) (he : ∀ i, i ≤ F i) (hz : F 0 = 0) (d : ℕ) :
    d < F^[d] 1 ↔ (back F)^[d] d = 0 := by
  rw [← not_le,dual_iterate hm he hz]
  omega

end Erdos677.EscapeAdjoint
