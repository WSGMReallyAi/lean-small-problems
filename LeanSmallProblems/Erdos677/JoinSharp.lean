module

public import LeanSmallProblems.Erdos677.JoinMoments

/-!
# 只记录到 r 阶交数时的两套出现模式

左右位置集均有 r 个元素。每个 (U,V) 表示恰好出现在左边 U、
右边 V 的标签。把有符号重数的正、负部分分别用于两个系统。
-/

@[expose] public section
namespace Erdos677.JoinSharp
open Finset

variable {α : Type*} [DecidableEq α] {A B L R C D U V : Finset α}

def gate (A U : Finset α) : ℤ := if A ⊆ U then 1 else 0

def sign (U : Finset α) := (-1 : ℤ) ^ #U

def shift (C U : Finset α) : ℤ :=
  (if U = C then 1 else 0) - (if U = ∅ then 1 else 0)

def signed (C D U V : Finset α) :=
  sign U * sign V + sign U * shift D V + shift C U * sign V

def read (L A : Finset α) (f : Finset α → ℤ) :=
  ∑ U ∈ L.powerset, gate A U * f U

def shared (L R A B : Finset α) (f : Finset α → Finset α → ℤ) :=
  ∑ U ∈ L.powerset, ∑ V ∈ R.powerset, gate A U * gate B V * f U V

theorem cancel (h : #A < #L) : read L A sign = 0 := by
  obtain ⟨x,hx,ha⟩ := exists_mem_notMem_of_card_lt_card h
  unfold read
  conv_lhs => arg 1; rw [← insert_erase hx]
  rw [sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro U hU
  have hn : x ∉ U := notMem_mono (mem_powerset.mp hU) (notMem_erase _ _)
  have he : A ⊆ insert x U ↔ A ⊆ U := by
    refine ⟨fun h y hy => ?_,fun h => h.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (h hy)).resolve_left (by rintro rfl; contradiction)
  simp [gate,he,sign,card_insert_of_notMem hn,pow_succ]

theorem zero_shift (hc : C ⊆ L) : read L ∅ (shift C) = 0 := by
  simp [read,gate,shift,sum_sub_distrib,hc]

theorem factor (L R A B C D : Finset α) :
    shared L R A B (signed C D) =
      read L A sign * read R B sign + read L A sign * read R B (shift D) +
      read L A (shift C) * read R B sign := by
  unfold read shared
  simp only [sum_mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  unfold signed
  ring

theorem vanish (hc : C ⊆ L) (hd : D ⊆ R) (he : #L = #R) (hr : 0 < #L)
    (h : #A + #B ≤ #L) : shared L R A B (signed C D) = 0 := by
  rw [factor]
  by_cases ha : #A < #L
  · rw [cancel ha]
    by_cases hb : #B < #R
    · simp [cancel hb]
    · simp [show A = ∅ from card_eq_zero.mp (by omega),zero_shift hc]
  · simp [show B = ∅ from card_eq_zero.mp (by omega),
      cancel (A := ∅) (L := R) (by rw [card_empty]; omega),
      zero_shift hd]

theorem coincide (hc : C ⊆ L) (hd : D ⊆ R) (he : #L = #R) (hr : 0 < #L)
    (h : #A + #B ≤ #L) :
    shared L R A B (fun U V => max (signed C D U V) 0) =
    shared L R A B (fun U V => max (-signed C D U V) 0) := by
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (vanish hc hd he hr h)
  unfold shared
  simp only [← sum_sub_distrib,← mul_sub]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  rw [show ∀ z : ℤ, max z 0 - max (-z) 0 = z from by intro z; omega]

theorem side (hc : C ≠ ∅) (hd : D ≠ ∅) (hu : U ≠ ∅) (hv : V ≠ ∅) :
    signed C D U ∅ = (if U = C then 1 else 0) ∧
    signed C D ∅ V = (if V = D then 1 else 0) := by
  simp [signed,shift,sign,hc.symm,hd.symm,hu,hv]

end Erdos677.JoinSharp
