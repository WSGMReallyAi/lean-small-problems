module

public import LeanSmallProblems.Erdos677.Short

/-!
# 共同尺度的选择和不等总积下的排除

先保留所有满足窗口与首项下界的尺度，其中最大者同时最有利于
所有行列的余量上界。这一步不要求尺度集合是区间。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Period

variable {k Z m n : ℕ}

theorem choose_scale {ι : Type*} {T : Finset ℕ} {r u : ι → ℕ}
    (hz : Z ∈ T) (hr : ∀ i, Z * r i ≤ u i)
    (hmax : ∀ z ∈ T, (∀ i, z * r i ≤ u i) → z ≤ Z) :
    (∃ z ∈ T, ∀ i, close k z (r i) (u i)) ↔ ∀ i, close k Z (r i) (u i) := by
  refine ⟨?_,fun h ↦ ⟨Z,hz,h⟩⟩
  rintro ⟨z,hz',hh⟩ i
  have hl := hmax z hz' (fun i ↦ (hh i).1)
  exact ⟨hr i,(Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hl) _)) _).trans ((hh i).2.trans hl)⟩

lemma no_carry {i r u : ℕ} (hi : i ∈ Ioc 0 k) (h : close k Z r u) :
    carry m k Z i u r = 0 := by
  apply Nat.div_eq_of_lt
  have hl : low m k i ≤ Nat.lcmUpto k := Nat.gcd_le_right _ (Nat.lcmUpto_pos _)
  have hh := Nat.mul_le_mul_right (u - Z * r) hl
  have := mem_Ioc.mp hi
  have := h.2
  omega

theorem residue_test {r s : ℕ → ℕ} (hk : 0 < k) (hz : 0 < Z)
    (he : lcmInterval m k = lcmInterval n k)
    (hr : ∀ i ∈ Ioc 0 k, 0 < r i ∧ close k Z (r i) (rows m n k i))
    (hs : ∀ j ∈ Ioc 0 k, 0 < s j ∧ close k Z (s j) (cols m n k j))
    (p : ℕ) :
    (coef n m k * ∏ j ∈ Ioc 0 k, s j).factorization p ≡
      (coef m n k * ∏ i ∈ Ioc 0 k, r i).factorization p [MOD k] := by
  obtain ⟨x,y,hx,hy,h⟩ := ratio_power (r := r) (s := s) (a := 0) (b := 0) hk hz he
    (fun i hi ↦ ⟨(hr i hi).1,(hr i hi).2.1,no_carry hi (hr i hi).2⟩)
    (fun j hj ↦ ⟨(hs j hj).1,(hs j hj).2.1,no_carry hj (hs j hj).2⟩)
  exact power_residue hx hy (Nat.mul_pos (coef_pos _ _ _) (prod_pos fun j hj ↦ (hs j hj).1))
    (Nat.mul_pos (coef_pos _ _ _) (prod_pos fun i hi ↦ (hr i hi).1)) h p

end Erdos677.Height
