module

public import Mathlib

/-!
# 从各位置的两个系数恢复共同间距

行、列系数为 r i、r i + c i。仅保留比值的次序和首尾宽度，
无须预先指定间距、起点或余因子。
-/

@[expose] public section
namespace Erdos677.SlotSpan
open Finset

def gap (n : ℕ) (c : ℕ → ℕ) := (range (n + 1)).lcm c

def point (n : ℕ) (r c : ℕ → ℕ) (i : ℕ) := r i * (gap n c / c i)

def slopes (n : ℕ) (r c : ℕ → ℕ) :=
  ∀ i < n, r i * c (i + 1) < r (i + 1) * c i

def fit (n X d : ℕ) (r c t : ℕ → ℕ) :=
  ∀ i ≤ n, X + i = r i * t i ∧ X + d + i = (r i + c i) * t i

variable {n X d i j : ℕ} {r c t : ℕ → ℕ}

lemma divides (c : ℕ → ℕ) (hi : i ≤ n) : c i ∣ gap n c :=
  dvd_lcm (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma pos (hc : ∀ i ≤ n, 0 < c i) : 0 < gap n c :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi =>
    (hc i (Nat.le_of_lt_succ (mem_range.mp hi))).ne')

lemma recover (c : ℕ → ℕ) (hi : i ≤ n) : c i * (gap n c / c i) = gap n c :=
  Nat.mul_div_cancel' (divides c hi)

lemma identity (r c : ℕ → ℕ) (hi : i ≤ n) :
    point n r c i * c i = r i * gap n c := by
  rw [point,mul_assoc,Nat.div_mul_cancel (divides c hi)]

lemma strict (hc : ∀ i ≤ n, 0 < c i) (hi : i ≤ n) (hj : j ≤ n) :
    point n r c i < point n r c j ↔ r i * c j < r j * c i := by
  rw [← Nat.mul_lt_mul_right (Nat.mul_pos (hc i hi) (hc j hj)),
    ← mul_assoc,identity r c hi,mul_comm (c i) (c j),← mul_assoc,identity r c hj,
    mul_right_comm (r i),mul_right_comm (r j),Nat.mul_lt_mul_right (pos hc)]

lemma scaled (h : fit n X d r c t) (hi : i ≤ n) : c i * t i = d := by
  obtain ⟨h₁,h₂⟩ := h i hi
  rw [add_mul] at h₂
  omega

lemma forced (hn : 0 < n) (h : fit n X d r c t) : gap n c = d := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i hi => ?_
    exact (dvd_mul_right _ _).trans (scaled h (Nat.le_of_lt_succ (mem_range.mp hi))).dvd
  have aux (j : ℕ) (hj : j ≤ n) : d ∣ gap n c * (X + j) := by
    rw [(h j hj).1]
    have hd : d ∣ gap n c * t j := by
      rw [← scaled h hj]
      exact Nat.mul_dvd_mul (divides c hj) dvd_rfl
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right hd _
  have hh := Nat.dvd_sub (aux 1 hn) (aux 0 (Nat.zero_le n))
  rwa [← Nat.mul_sub,show X + 1 - (X + 0) = 1 by omega,mul_one] at hh

lemma unique (hn : 0 < n) (hc : ∀ i ≤ n, 0 < c i) (h : fit n X d r c t)
    (hi : i ≤ n) : t i = gap n c / c i ∧ point n r c i = X + i := by
  have ht : gap n c / c i = t i := by
    rw [forced hn h,← scaled h hi,Nat.mul_div_cancel_left _ (hc i hi)]
  exact ⟨ht.symm, by rw [point,ht,(h i hi).1]⟩

lemma fill {f : ℕ → ℕ} (hs : ∀ i < n, f i < f (i + 1))
    (hw : f n ≤ f 0 + n) : ∀ i ≤ n, f i = f 0 + i := by
  have low (i) (hi : i ≤ n) : f 0 + i ≤ f i := by
    induction i with
    | zero => simp
    | succ i ih => have := ih (by omega); have := hs i (by omega); omega
  intro i hi
  have up : f i ≤ f 0 + i := by
    induction hi using Nat.decreasingInduction with
    | self => exact hw
    | of_succ j hj ih => have := hs j (by omega); omega
  exact le_antisymm up (low i hi)

lemma exact_fit (hc : ∀ i ≤ n, 0 < c i) (hs : slopes n r c)
    (hw : point n r c n ≤ point n r c 0 + n) :
    fit n (point n r c 0) (gap n c) r c (fun i => gap n c / c i) := by
  have hi (i) (h : i < n) : point n r c i < point n r c (i + 1) :=
    (strict hc (by omega) (by omega)).mpr (hs i h)
  intro i h
  have e := (fill hi hw i h).symm
  exact ⟨e,by rw [add_right_comm,e,add_mul,recover c h]; rfl⟩

theorem criterion (hn : 0 < n) (hc : ∀ i ≤ n, 0 < c i) :
    (∃ X d t, fit n X d r c t) ↔ slopes n r c ∧ point n r c n ≤ point n r c 0 + n := by
  constructor
  · rintro ⟨X,d,t,h⟩
    have H := fun i hi => (unique hn hc h (i := i) hi).2
    constructor
    · intro i hi
      rw [← strict hc (by omega : i ≤ n) (by omega : i + 1 ≤ n), H _ (by omega), H _ (by omega)]
      omega
    · rw [H _ le_rfl,H _ (Nat.zero_le n),add_zero]
  · rintro ⟨hs,hw⟩
    exact ⟨_,_,_,exact_fit hc hs hw⟩

end Erdos677.SlotSpan
