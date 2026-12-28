module

public import LeanSmallProblems.Erdos677.JoinTrace

/-!
# 重数一时只需单点计数与两点交数

每个读数都可在单一位置或一对位置上计算，不需要给出两个并的值。
-/

@[expose] public section
namespace Erdos677.JoinKernel
open Finset JoinMoments JoinTrace SpectrumJoin

variable {ι α : Type*}

noncomputable def bit (E : ι → α → Prop) (i : ι) (q : α) : ℤ := by
  classical
  exact if E i q then 1 else 0

noncomputable def rank (E : ι → α → Prop) (s : Finset α) (i : ι) :=
  ∑ q ∈ s, bit E i q

noncomputable def joint (E : ι → α → Prop) (s : Finset α) (i j : ι) :=
  ∑ q ∈ s, bit E i q * bit E j q

noncomputable def weight (E : ι → α → Prop) (s : Finset α) (I : Finset ι) :=
  ∑ i ∈ I, rank E s i

noncomputable def cross (E : ι → α → Prop) (s : Finset α) (I J : Finset ι) :=
  ∑ i ∈ I, ∑ j ∈ J, joint E s i j

variable {E : ι → α → Prop} {s : Finset α} {I J : Finset ι}

theorem count (E : ι → α → Prop) (I : Finset ι) (q : α) :
    ∑ i ∈ I, bit E i q = (hits E I q : ℤ) := by
  classical
  simp [bit,hits]

theorem singles (E : ι → α → Prop) (s : Finset α) (I : Finset ι) :
    weight E s I = ∑ q ∈ s, (hits E I q : ℤ) := by
  unfold weight rank
  rw [sum_comm]
  simp_rw [count]

theorem pairs (E : ι → α → Prop) (s : Finset α) (I J : Finset ι) :
    cross E s I J = ∑ q ∈ s, (hits E I q : ℤ) * hits E J q := by
  unfold cross joint
  calc
    _ = ∑ i ∈ I, ∑ q ∈ s, bit E i q * hits E J q := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [← mul_sum,count]
    _ = _ := by rw [sum_comm]; simp_rw [← sum_mul,count]

theorem difference (h : Frame E I J s 1) :
    missed s (hits E I) (hits E J) = weight E s I + weight E s J - 2 * cross E s I J := by
  rw [first_order h.cap,singles,singles,pairs]
  unfold moment eval
  simp only [pow_zero,pow_one,mul_one]
  rw [← sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  ring

theorem criterion (h : Frame E I J s 1) :
    same E I J ↔ weight E s I + weight E s J = 2 * cross E s I J := by
  rw [compare h,← missing_iff,difference h,sub_eq_zero]

end Erdos677.JoinKernel
