module

public import LeanSmallProblems.Erdos677.SpectrumJoin
public import LeanSmallProblems.Erdos677.SpectrumGrowth
public import LeanSmallProblems.Erdos677.RepeatBase

/-!
# 从并半格的单次出现判据回到 677

两个等长区间的并上，若一个素数幂命中同一段至少两项，
则它一定命中另一段。故判定两段相等只需判断合并后的各层是否重复。
-/

@[expose] public section
namespace Erdos677.SpectrumSingle
open Finset SpectrumJoin SpectrumBlock

def block (m k : ℕ) : Finset ℕ := Icc (m + 1) (m + k)
def carries (i q : ℕ) := IsPrimePow q ∧ q ∣ i

variable {n m k q : ℕ}

theorem occurs : seen carries (block m k) q ↔ IsPrimePow q ∧ q ∣ lcmInterval m k := by
  rw [← convert]
  constructor
  · rintro ⟨i,hi,hq,hd⟩
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    exact ⟨hq,hd.trans (entry hl hr)⟩
  · rintro ⟨hq,hd⟩
    obtain ⟨i,hl,hr,h⟩ := (hit (by omega : 0 < m + 1) hq).mp hd
    exact ⟨i,mem_Icc.mpr ⟨hl,hr⟩,hq,h⟩

theorem identify :
    same carries (block m k) (block n k) ↔ lcmInterval m k = lcmInterval n k := by
  simp only [same,occurs]
  refine ⟨fun h => Nat.dvd_antisymm ?_ ?_,fun h _ => by rw [h]⟩
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    exact hf ((h q).mp ⟨hq,hd⟩).2
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    exact hf ((h q).mpr ⟨hq,hd⟩).2

theorem balanced (m n k : ℕ) : repeats carries (block m k) (block n k) := by
  rintro q i j hi hj hn ⟨hq,h₁⟩ ⟨_,h₂⟩
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have hl : q ≤ k := by
    rcases lt_or_gt_of_ne hn with h|h
    · have := Nat.le_of_dvd (by omega : 0 < j - i) (Nat.dvd_sub h₂ h₁)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < i - j) (Nat.dvd_sub h₁ h₂)
      omega
  exact occurs.mpr ⟨hq,(Cross.upto hq.pos hl).trans (Signal.base_dvd _ _)⟩

theorem reformulate (hm : n + k ≤ m) :
    lcmInterval m k ≠ lcmInterval n k ↔ single carries (block m k ∪ block n k) := by
  have hd : Disjoint (block m k) (block n k) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    omega
  rw [← distinguish hd (balanced _ _ _) (balanced _ _ _),identify]

theorem statement : StatementFC ↔ ∀ m n k : ℕ, 0 < k → n + k ≤ m →
    single carries (block m k ∪ block n k) :=
  ⟨fun h m n k hk hm => (reformulate hm).mp (h m n k hk hm),
    fun h m n k hk hm => (reformulate hm).mpr (h m n k hk hm)⟩

end Erdos677.SpectrumSingle
