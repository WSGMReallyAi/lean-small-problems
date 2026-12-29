module

public import Mathlib

/-!
# 取等时在无穷远点分离一个分支所需的次数
-/

@[expose] public section
namespace Erdos677.PoleTrace
open Finset

variable {k d l s e : ℕ}

/-- d 个不同极限值，每个对应 l 条分支。其余 d - 2 组上对数导数有零点。 -/
theorem ceiling (hl : 0 < l) (hd : 4 * l ≤ d) (hkl : k = d * l)
    (ht : (d - 2) * s ≤ d * (k - 2)) (hk : 5 ≤ k) :
    s + 2 ≤ k + 2 * l := by
  by_contra! h
  have hd' : 2 ≤ d := by omega
  have ht' : d * s + 2 * d ≤ d * k + 2 * s := by
    rw [Nat.sub_mul, Nat.mul_sub] at ht
    have h₁ := Nat.mul_le_mul_right s hd'
    have h₂ := Nat.mul_le_mul_left d (by omega : 2 ≤ k)
    rw [mul_comm d 2] at *
    omega
  have he := Nat.mul_le_mul_left (d - 2) (by omega : k + 2 * l ≤ s + 1)
  rw [Nat.sub_mul,Nat.sub_mul] at he
  have h₁ := Nat.mul_le_mul_right (k + 2 * l) hd'
  have h₂ := Nat.mul_le_mul_right (s + 1) hd'
  have hw : d * (k + 2 * l) + 2 * (s + 1) ≤ d * (s + 1) + 2 * (k + 2 * l) := by omega
  nlinarith only [hw,ht',hd,hkl]

lemma roundUp (he : 0 < e) (w : ℕ) :
    ∃ r j : ℕ, r ≤ w ∧ j < e ∧ r * e = w + j := by
  have h : ∃ r : ℕ, w ≤ r * e := ⟨w,Nat.le_mul_of_pos_right _ he⟩
  let r := Nat.find h
  have hr : w ≤ r * e := Nat.find_spec h
  have hs : r ≤ w := Nat.find_min' h (Nat.le_mul_of_pos_right _ he)
  refine ⟨r,r * e - w,hs,?_,by omega⟩
  by_cases hz : r = 0
  · simp [hz,he]
  have hn : ¬ w ≤ (r - 1) * e := Nat.find_min h (by change r - 1 < r; omega)
  rw [Nat.sub_mul,one_mul] at hn
  omega

/-- 测试式由 l - 1 条分离直线、r 个近似因子和 j 个横坐标因子组成。 -/
theorem selector (hk : 5 ≤ k) (hl : 0 < l) (hd : 4 * l ≤ d) (hkl : k = d * l)
    (hs : 0 < s) (ht : (d - 2) * s ≤ d * (k - 2)) (he : 0 < e) (hel : e ≤ l) :
    ∃ r j : ℕ, l - 1 + l * r + j + 3 ≤ k ∧ k + r * e = s + l + 1 + j := by
  by_cases ha : s + l + 1 ≤ k
  · exact ⟨0,k - (s + l + 1),by simp; omega,by simp; omega⟩
  obtain ⟨r,j,hr,hj,hw⟩ := roundUp he (s + l + 1 - k)
  have hu := ceiling hl hd hkl ht hk
  refine ⟨r,j,?_,by omega⟩
  have hr' := Nat.mul_le_mul_left l (by omega : r + 1 ≤ 3 * l)
  have hd' := Nat.mul_le_mul_right l hd
  by_cases h1 : l = 1
  · subst l
    simp only [one_mul] at *
    omega
  have hb : 3 * l * l + l + 1 ≤ k := by
    have hl' : 2 ≤ l := by omega
    nlinarith only [hd',hkl,hl',Nat.mul_le_mul_left l hl']
  rw [Nat.mul_succ] at hr'
  rw [← mul_assoc, mul_comm l 3] at hr'
  omega

end Erdos677.PoleTrace
