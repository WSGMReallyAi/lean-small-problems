module

public import LeanSmallProblems.Erdos677.HitTransfer

/-!
# 晚段最小缺额的两侧估计

长段用晚段中的全部素数，极大间距用最小公倍数的增长。
对晚起点的中间长度，允许覆盖丢失少量带标记的位置。
-/

@[expose] public section
namespace Erdos677.HitMinimum
open Finset HitDefect HitTransfer JetDefect

variable {x y k W D Q : ℕ}

def unitMark (Q D A : ℕ) := marked Q A ∧ A.Coprime (Nat.lcmUpto D)

/-- 保留一对近点时，晚段所有与小周期互素的标记都要丢失。 -/
theorem late (hy : x + k ≤ y) (ht : (k - 1) * (y + k + (x + k)) < Q * Q) (hD : 0 < D) :
    (window (marked Q) y k).card ≤ k / D + 1 + (lost y x k Q).card ∨
    (window (unitMark Q D) y k).card ≤ (lost y x k Q).card := by
  classical
  by_cases hl : (window (shared x k Q) y k).card ≤ k / D + 1
  · exact Or.inl ((surviving (x := y) (a := y) (k := k) (w := k) le_rfl le_rfl x Q).trans
      (Nat.add_le_add_right hl _))
  have hs : window (shared x k Q) y k ⊆ Ioc y (y + k) := filter_subset _ _
  obtain ⟨A,ha,B,hb,hab,hd⟩ := HitCount.pair hs hD (lt_of_not_ge hl)
  right
  apply card_le_card_of_injOn fun i => i - y
  · intro C hc
    obtain ⟨hC,hm,hcop⟩ := mem_filter.mp hc
    have hn : ¬shared x k Q C := fun h =>
      HitDefect.reverse hy ht (hs ha) (hs hb) hC
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 h
        (Nat.Coprime.of_dvd_right (Cross.upto (by omega) hd) hcop)
    rw [mem_Ioc] at hC
    apply mem_filter.mpr
    dsimp only
    rw [Nat.add_sub_of_le hC.1.le]
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm,hn⟩
  intro i hi j hj he
  have := mem_Ioc.mp (mem_filter.mp hi).1
  have := mem_Ioc.mp (mem_filter.mp hj).1
  dsimp only at he
  omega

theorem height (hk : 0 < k) (hy : x + k ≤ y) (hs : defect y x k ≤ W ^ k) :
    y < 4 * W * (x + k) := by
  by_contra! hh
  have ht := ReturnFirst.scaled hk (by omega : k ≤ y) W hh
  have hm : common y x k ≤ lcmInterval x k :=
    Nat.le_of_dvd (lcmInterval_pos _ _) (Nat.gcd_dvd_right _ _)
  exact ht.not_ge ((JetDefect.split y x k).symm.trans_le (Nat.mul_le_mul hs hm))

theorem primes (S : Finset ℕ) (hy : x + k ≤ y)
    (hp : ∀ p ∈ S, p.Prime ∧ p ∈ Ioc y (y + k)) :
    (∏ p ∈ S, p) ∣ defect y x k := by
  apply prod_dvd_of_isRelPrime
  · intro p h₁ q h₂ hn
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp _ h₁).1 (hp _ h₂).1).mpr hn)
  intro p h
  exact prime_dvd hy (hp _ h).1 (hp _ h).2

theorem upper (x y k : ℕ) :
    defect y x k * Nat.lcmUpto k ≤ Nat.lcmUpto (y + k) := by
  have h : Nat.lcmUpto k ∣ common y x k :=
    Nat.dvd_gcd (Signal.base_dvd _ _) (Signal.base_dvd _ _)
  have hp : 0 < common y x k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  apply (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp h)).trans
  rw [JetDefect.split]
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  apply Finset.lcm_dvd
  intro i hi
  have := mem_Ioc.mp hi
  exact Cross.upto (by dsimp; omega) this.2

/-- 令早段从 0 开始，晚段紧接在它之后。此时上界逐项取等。 -/
theorem sharp (k : ℕ) : defect k 0 k * Nat.lcmUpto k = Nat.lcmUpto (k + k) := by
  have hh : common k 0 k = Nat.lcmUpto k := by
    rw [common, lcmInterval_zero_eq_lcmUpto]
    exact Nat.gcd_eq_right (Signal.base_dvd _ _)
  rw [← hh, JetDefect.split]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have := mem_Ioc.mp hi
    exact Cross.upto (by dsimp; omega) this.2
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro i hi
  have hi' := mem_Ioc.mp hi
  change i ∣ lcmInterval k k
  by_cases h : i ≤ k
  · exact (Cross.upto hi'.1 h).trans (Signal.base_dvd _ _)
  exact dvd_lcmInterval (by omega) (by omega)

end Erdos677.HitMinimum
