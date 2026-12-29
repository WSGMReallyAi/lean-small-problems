module

public import Mathlib

/-!
# 只依赖位移的可加校正恰是仿射校正
-/

@[expose] public section
namespace Erdos677.DemandAffine
open Finset

variable {k q i j : ℕ} {R S T : ℕ → ℤ}

/-- 编号从一开始，位移 j-i 放在第 k+j-i 条线上。 -/
def linearRead (k : ℕ) (R S T : ℕ → ℤ) :=
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, S j - R i = T (k + j - i)

def slope (k : ℕ) (T : ℕ → ℤ) := T (k + 1) - T k

lemma diag (h : linearRead k R S T) (hi : i ∈ Ioc 0 k) :
    S i - R i = T k := by
  simpa only [Nat.add_sub_cancel] using h i hi i hi

lemma step (h : linearRead k R S T) (hi : 0 < i) (hu : i < k) :
    R (i + 1) = R i + slope k T ∧ S (i + 1) = S i + slope k T := by
  have hl : i ∈ Ioc 0 k := mem_Ioc.mpr ⟨hi,hu.le⟩
  have hr : i + 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega,hu⟩
  have ha := h i hl (i + 1) hr
  rw [show k + (i + 1) - i = k + 1 by omega] at ha
  have := diag h hl
  have := diag h hr
  unfold slope
  omega

theorem affine (h : linearRead k R S T) (hi : i ∈ Ioc 0 k) :
    R i = R 1 + (i - (1 : ℤ)) * slope k T ∧
    S i = S 1 + (i - (1 : ℤ)) * slope k T := by
  rw [mem_Ioc] at hi
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : i = 0
    · subst i
      simp
    have h₁ := step h (i := i) (by omega) (by omega)
    obtain ⟨hr,hs⟩ := ih (by omega)
    rw [h₁.1,h₁.2,hr,hs,Nat.cast_succ]
    constructor <;> ring

theorem correction (h : linearRead k R S T) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    T (k + j - i) = T k + (j - (i : ℤ)) * slope k T := by
  have hx := mem_Ioc.mp hi
  have he := diag h (show 1 ∈ Ioc 0 k from mem_Ioc.mpr ⟨by omega,by omega⟩)
  rw [← h i hi j hj,(affine h hj).2,(affine h hi).1,← he]
  ring

theorem converse {a b s : ℤ}
    (hr : ∀ i ∈ Ioc 0 k, R i = a + (i : ℤ) * s)
    (hs : ∀ j ∈ Ioc 0 k, S j = b + (j : ℤ) * s)
    (ht : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, T (k + j - i) = b - a + (j - (i : ℤ)) * s) :
    linearRead k R S T := by
  intro i hi j hj
  rw [hr i hi,hs j hj,ht i hi j hj]
  ring

theorem wrap (hk : 0 < k) (hl : k ≤ q) (hu : q + 2 ≤ 2 * k)
    (h : linearRead k R S T) (he : T 1 = T (q + 1)) : slope k T = 0 := by
  have h₁ : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega,hk⟩
  have h₂ : k ∈ Ioc 0 k := mem_Ioc.mpr ⟨hk,le_rfl⟩
  have h₃ : q + 2 - k ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega,by omega⟩
  have ha := correction h h₂ h₁
  have hb := correction h h₁ h₃
  rw [show k + 1 - k = 1 by omega] at ha
  rw [show k + (q + 2 - k) - 1 = q + 1 by omega, Nat.cast_sub (by omega : k ≤ q + 2)] at hb
  push_cast at ha hb
  rw [ha,hb] at he
  have hq : (q : ℤ) ≠ 0 := by omega
  apply (mul_eq_zero.mp (show (q : ℤ) * slope k T = 0 by linear_combination -he)).resolve_left hq

end Erdos677.DemandAffine
