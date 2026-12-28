module

public import LeanSmallProblems.Erdos677.SpectrumAtom
public import LeanSmallProblems.Erdos677.SpectrumTranslate

/-!
# 连续整数的任意子集损耗只需每个子区间的一位信息

两段在所有位置对上「局部比值是否为 1」的回答相同，当且仅当
两段所有对应子集的损耗相同。这里的局部比值是四个区间最小公倍数的交比。
-/

@[expose] public section
namespace Erdos677.SpectrumBits
open Finset SpectrumBlock SpectrumAtom SpectrumProfile

variable {m n k i j q : ℕ}

def bits (m n k : ℕ) := ∀ i j : ℕ, i < j → j < k →
  (atom (m + i) (m + j) = 1 ↔ atom (n + i) (n + j) = 1)

theorem read (hm : 0 < m) (hn : 0 < n) (hb : bits m n k) (hj : j < k)
    (hi : i < j) : (m + i).gcd (m + j) ∣ (n + i).gcd (n + j) := by
  by_contra h
  obtain ⟨q,hq,hd,hnq⟩ := witness h
  obtain ⟨hl,hr⟩ := Nat.dvd_gcd_iff.mp hd
  have hg : q ∣ j - i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hr hl
  have hh := Nat.le_of_dvd (by omega : 0 < j - i) hg
  have hp := hq.pos
  have hu := hb i (i + q) (by omega) (by omega)
  rw [unit_iff (by omega) (by omega),unit_iff (by omega : 0 < n + i) (by omega),
    show m + (i + q) - (m + i) = q by omega,
    show n + (i + q) - (n + i) = q by omega] at hu
  have h₁ : q ∣ n + i := by
    by_contra ha
    exact (hu.mpr fun hx => ha hx.2) ⟨hq,hl⟩
  apply hnq
  refine Nat.dvd_gcd h₁ ?_
  rw [show n + j = n + i + (j - i) by omega]
  exact dvd_add h₁ hg

theorem pairs (hm : 0 < m) (hn : 0 < n) :
    bits m n k ↔ equalPairs (range k) (m + ·) (n + ·) := by
  constructor
  · intro h i hi j hj hn'
    have hs : bits n m k := fun u v a b => (h u v a b).symm
    have he : ∀ u v, u < v → v < k →
        (m + u).gcd (m + v) = (n + u).gcd (n + v) :=
      fun _ _ a b => Nat.dvd_antisymm (read hm hn h b a) (read hn hm hs b a)
    rcases lt_or_gt_of_ne hn' with hl|hl
    · exact he i j hl (mem_range.mp hj)
    · dsimp
      rw [Nat.gcd_comm,Nat.gcd_comm (n + i)]
      exact he j i hl (mem_range.mp hi)
  · intro h i j hi hj
    have he := h i (mem_range.mpr (hi.trans hj)) j (mem_range.mpr hj) hi.ne
    have equiv : j - i ∣ m + i ↔ j - i ∣ n + i := by
      have aux : ∀ t : ℕ, j - i ∣ t + i ↔ j - i ∣ (t + i).gcd (t + j) := by
        intro t
        refine ⟨fun hd => Nat.dvd_gcd hd ?_,fun hd => hd.trans (Nat.gcd_dvd_left _ _)⟩
        rw [show t + j = t + i + (j - i) by omega]
        exact dvd_add hd dvd_rfl
      rw [aux m,aux n,he]
    rw [unit_iff (by omega) (by omega),unit_iff (by omega : 0 < n + i) (by omega),
      Nat.add_sub_add_left,Nat.add_sub_add_left,equiv]

theorem all_subsets (hm : 0 < m) (hn : 0 < n) :
    bits m n k ↔ ∀ T ⊆ range k, defect T (m + ·) = defect T (n + ·) := by
  rw [pairs hm hn]
  exact profile (fun i _ => Nat.add_pos_left hm i) (fun i _ => Nat.add_pos_left hn i)

end Erdos677.SpectrumBits
