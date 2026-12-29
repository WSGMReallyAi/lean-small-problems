module

public import Mathlib

/-!
# 多项式矩阵方程的截断与非零常数坐标
-/

@[expose] public section
namespace Erdos677.RowWindow
open Finset Polynomial
noncomputable section

variable {ι κ : Type*} [Fintype ι] {A : κ → ι → ℚ[X]} {c : ι → ℚ[X]}

def act (A : κ → ι → ℚ[X]) (c : ι → ℚ[X]) (j : κ) := ∑ i, A j i * c i

def take (B : ℕ) (p : ℚ[X]) := ∑ i ∈ range (B + 1), monomial i (p.coeff i)

lemma low (B : ℕ) (p : ℚ[X]) : (take B p).natDegree ≤ B := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

lemma read {n B : ℕ} (hn : n ≤ B) (p : ℚ[X]) :
    (take B p).coeff n = p.coeff n := by
  rw [take,finsetSum_coeff,sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le hn))]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

lemma clean (hc : c ≠ 0) (ha : ∀ j, act A c j = 0) :
    ∃ d : ι → ℚ[X], (∃ i, (d i).coeff 0 ≠ 0) ∧ ∀ j, act A d j = 0 := by
  classical
  have hs : ∃ n : ℕ, ∃ i, (c i).coeff n ≠ 0 := by
    by_contra! h
    exact hc (funext fun i => by ext n; simp [h])
  let t := Nat.find hs
  have hh (i) : X ^ t ∣ c i := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    by_contra hu
    exact hn.not_ge (Nat.find_min' hs ⟨i,hu⟩)
  choose d hd using hh
  refine ⟨d,?_,?_⟩
  · obtain ⟨i,hi⟩ := Nat.find_spec hs
    change (c i).coeff t ≠ 0 at hi
    rw [hd,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at hi
    exact ⟨i,hi⟩
  intro j
  apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R := ℚ)))
  rw [mul_zero,← ha j,act,act,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hd]; ring

def shift (B m : ℕ) (c : ι → ℚ[X]) (i : ι) := take B (X ^ m * c i)

lemma initial (ha : ∀ j, act A c j = 0) (B m : ℕ) (j : κ) :
    X ^ (B + 1) ∣ act A (shift B m c) j := by
  have he : act A (shift B m c) j =
      ∑ i, A j i * (take B (X ^ m * c i) - X ^ m * c i) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    have hz : ∑ i, A j i * (X ^ m * c i) = 0 := by
      rw [← mul_zero (X ^ m : ℚ[X]),← ha j,act,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hz,sub_zero]
    rfl
  rw [he]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  refine X_pow_dvd_iff.mpr fun n hn => ?_
  rw [coeff_sub,read (Nat.le_of_lt_succ hn),sub_self]

end
end Erdos677.RowWindow
