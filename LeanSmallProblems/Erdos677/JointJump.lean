module

public import LeanSmallProblems.Erdos677.JointRank

/-!
# 用差分恢复任意长的分段常数与稀疏偏移

两端补零。相邻差的前缀幂和比原序列多消失一阶。
-/

@[expose] public section
namespace Erdos677.JointJump
open Finset Polynomial CutSeries
variable {k N : ℕ} {u : ℕ → ℤ} {S : Finset ℕ}

def jump (k : ℕ) (u : ℕ → ℤ) (i : ℕ) : ℤ :=
  (if i ≤ k then u i else 0) - (if 1 < i then u (i - 1) else 0)

def flat (k : ℕ) (u : ℕ → ℤ) (S : Finset ℕ) : Prop :=
  ∀ i, 1 < i → i ≤ k → i ∉ S → u i = u (i - 1)

theorem parts (k : ℕ) (u v : ℕ → ℤ) :
    (∑ i ∈ Ioc 0 (k + 1), jump k u i * v i) =
      ∑ i ∈ Ioc 0 k, u i * (v i - v (i + 1)) := by
  have shift (d : ℕ) :
      (∑ i ∈ Ioc 0 (d + 1), (if 1 < i then u (i - 1) else 0) * v i) =
        ∑ i ∈ Ioc 0 d, u i * v (i + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le (d + 1)), ih, sum_Ioc_succ_top (Nat.zero_le d)]
      simp
  simp only [jump, sub_mul, sum_sub_distrib, shift, mul_sub]
  rw [sum_Ioc_succ_top (Nat.zero_le k)]
  simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left (mem_Ioc.mp hi).2]

theorem lower (r : ℕ) : ((X : Polynomial ℤ) ^ (r + 1) - (X - 1) ^ (r + 1)).natDegree ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (X : Polynomial ℤ) ^ (r + 1 + 1) - (X - 1) ^ (r + 1 + 1) =
        (X ^ (r + 1) - (X - 1) ^ (r + 1)) * X + (X - 1) ^ (r + 1) by ring]
    apply (natDegree_add_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) ?_
    · simpa using ih
    · rw [natDegree_pow, ← map_one (C : ℤ →+* Polynomial ℤ), natDegree_X_sub_C]
      simp

theorem next (hz : ∀ r ≤ N, moment k u r = 0) :
    ∀ r ≤ N + 1, moment (k + 1) (jump k u) r = 0 := by
  intro r hr
  rw [moment, parts k u (fun i ↦ (-(i : ℤ)) ^ r)]
  cases r with
  | zero => simp
  | succ r =>
    have hv := CutResidue.vanish hz ((lower r).trans (by omega))
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hv
    simpa only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg] using hv

theorem restore (hz : ∀ r ≤ N, moment k u r = 0)
    (hs : S.card ≤ N) (hf : flat k u S) : ∀ i ∈ Ioc 0 k, u i = 0 := by
  have hsize : (insert 1 (insert (k + 1) S)).card ≤ N + 1 + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hs)))
  have hj := CutLocal.sparse (next hz) hsize (by
    intro i hi h
    simp only [mem_Ioc, mem_insert, not_or] at hi h
    simp [jump, show i ≤ k by omega, show 1 < i by omega, hf i (by omega) (by omega) h.2.2])
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    have he := hj (i + 1) (mem_Ioc.mpr ⟨ha, by omega⟩)
    rw [jump, ite_eq_left hb, sub_eq_zero] at he
    rw [he]
    split
    · exact ih (mem_Ioc.mpr (by omega))
    · rfl

theorem outside {c : ℤ} (h : ∀ i ∈ Ioc 0 k, i ∉ S → u i = c) :
    flat k u (S ∪ S.image Nat.succ) := by
  intro i ha hb hi
  have h₁ : i ∉ S := fun he ↦ hi (mem_union_left _ he)
  have h₂ : i - 1 ∉ S := fun he ↦ hi (mem_union_right _
    (mem_image.mpr ⟨i - 1,he,by omega⟩))
  rw [h i (mem_Ioc.mpr (by omega)) h₁, h (i - 1) (mem_Ioc.mpr (by omega)) h₂]

end Erdos677.JointJump
