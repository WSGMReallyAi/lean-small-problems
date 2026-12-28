module

public import LeanSmallProblems.Erdos677.JoinKernel
public import LeanSmallProblems.Erdos677.SpectrumSingle

/-!
# 在正整数中，二点交数由同一个一元函数决定

去掉必定同时出现的低层，保留 q > k 的素数幂。两点共有的高层数
就是在这两个索引的最大公因数处读出的一点高层数。
-/

@[expose] public section
namespace Erdos677.JoinWindow
open Finset SpectrumSingle SpectrumJoin JoinTrace JoinKernel

variable {m n k q i j : ℕ}

def active (m n k : ℕ) := Ioc k (max m n + k)

theorem once (m : ℕ) (hq : k < q) : hits carries (block m k) q ≤ 1 := by
  classical
  unfold hits
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,_,hd⟩ := mem_filter.mp hi
  obtain ⟨hj,_,he⟩ := mem_filter.mp hj
  have := mem_Icc.mp hi
  have := mem_Icc.mp hj
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < j-i) (Nat.dvd_sub he hd)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < i-j) (Nat.dvd_sub hd he)
    omega

theorem active_frame (m n k : ℕ) :
    Frame carries (block m k) (block n k) (active m n k) 1 := by
  constructor
  · intro q hq
    have h₁ (u v : ℕ) (hu : u ≤ max m n) (hs : seen carries (block u k) q) :
        seen carries (block v k) q := by
      obtain ⟨i,hi,hp,hd⟩ := hs
      have h := mem_Icc.mp hi
      have h₂ := Nat.le_of_dvd (by omega : 0 < i) hd
      have h₃ : q ≤ k := le_of_not_gt fun hk => hq (mem_Ioc.mpr ⟨hk,by omega⟩)
      exact occurs.mpr ⟨hp,(Cross.upto hp.pos h₃).trans (Signal.base_dvd _ _)⟩
    exact ⟨h₁ _ _ (le_max_left _ _),h₁ _ _ (le_max_right _ _)⟩
  · intro q hq _ _
    exact ⟨once _ (mem_Ioc.mp hq).1,once _ (mem_Ioc.mp hq).1⟩

theorem reduce (s : Finset ℕ) (i j : ℕ) :
    joint carries s i j = rank carries s (i.gcd j) := by
  classical
  apply sum_congr rfl
  intro q _
  unfold bit carries
  rw [Nat.dvd_gcd_iff]
  split_ifs <;> simp_all

noncomputable def energy (m n k : ℕ) : ℤ :=
  let r := rank carries (active m n k)
  (∑ i ∈ block m k, r i) + (∑ j ∈ block n k, r j) -
    2 * ∑ i ∈ block m k, ∑ j ∈ block n k, r (i.gcd j)

theorem equal (m n k : ℕ) :
    lcmInterval m k = lcmInterval n k ↔ energy m n k = 0 := by
  rw [← identify,criterion (active_frame m n k)]
  simp only [energy,sub_eq_zero,weight,cross,reduce]

theorem statement :
    StatementFC ↔ ∀ m n k : ℕ, 0 < k → n + k ≤ m → energy m n k ≠ 0 := by
  simp only [StatementFC,ne_eq,equal]

end Erdos677.JoinWindow
