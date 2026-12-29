module

public import LeanSmallProblems.Erdos677.RelaySieve
public import LeanSmallProblems.Erdos677.SquareParity

/-!
# 每个位置一枚独有素数

两损耗的比为一个素数，且各位置的乘积都有一次独有因子。
任意选取的补集都不能产生平方权重比，包括空补集。
-/

@[expose] public section
namespace Erdos677.RelayMask
open Finset Period SquareParity

variable {a b k r n p : ℕ} {T : Finset ℕ}

def independent (a b k r : ℕ) := ∀ i ∈ Ioc 0 k, ∃ p : ℕ,
  ¬ p ∣ r ∧ (entry a b i).factorization p = 1 ∧
    ∀ j ∈ Ioc 0 k, j ≠ i → ¬ p ∣ entry a b j

lemma nonsquare (h : n.factorization p = 1) : ¬ IsSquare n := by
  rintro ⟨u,rfl⟩
  by_cases hz : u = 0
  · simp [hz] at h
  rw [Nat.factorization_mul hz hz,Finsupp.add_apply] at h
  omega

theorem unit (hi : independent a b k r) (ht : T ⊆ Ioc 0 k) (hne : T.Nonempty) :
    ∃ p : ℕ, ¬ p ∣ r ∧ (∏ i ∈ T, entry a b i).factorization p = 1 := by
  obtain ⟨i,h⟩ := hne
  obtain ⟨p,hp,hu,hs⟩ := hi i (ht h)
  refine ⟨p,hp,?_⟩
  have pos (j : ℕ) (hj : j ∈ T) : entry a b j ≠ 0 := by
    have := (mem_Ioc.mp (ht hj)).1
    unfold entry
    positivity
  rw [Nat.factorization_prod_apply pos,sum_eq_single_of_mem i h]
  · exact hu
  exact fun j hj he => Nat.factorization_eq_zero_of_not_dvd (hs j (ht hj) he)

theorem mask (hr : r.Prime) (hl : loss b k = r * loss a k)
    (hi : independent a b k r) (ht : T ⊆ Ioc 0 k) : ¬ IsSquare (weightRep a b k T) := by
  unfold weightRep
  rw [hl,show loss a k * (r * loss a k) = loss a k ^ 2 * r by ring,
    mul_assoc,SquareKernel.cancel (loss_pos a k)]
  rcases T.eq_empty_or_nonempty with he|hne
  · rw [he,prod_empty,mul_one]
    exact nonsquare hr.factorization_self
  obtain ⟨p,hp,hu⟩ := unit hi ht hne
  have hn : (∏ i ∈ T, entry a b i) ≠ 0 := by
    intro h
    simp [h] at hu
  apply nonsquare (p := p)
  rw [Nat.factorization_mul hr.ne_zero hn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp,hu,zero_add]

theorem rational (hr : r.Prime) (hl : loss b k = r * loss a k)
    (hi : independent a b k r) (ht : T ⊆ Ioc 0 k) :
    ¬ IsSquare ((((∏ i ∈ T, (a + i) : ℕ) : ℚ) / loss a k) /
      (((∏ i ∈ T, (b + i) : ℕ) : ℚ) / loss b k)) := by
  rw [weight_iff ht]
  exact mask hr hl hi ht

end Erdos677.RelayMask
