module

public import LeanSmallProblems.Erdos677.QuotientMix
public import LeanSmallProblems.Erdos677.QuotientCube

/-!
# 单侧、统一阶数的等价判据

右段每个位置只取前三项。完备性不使用两段最小公倍数的大小顺序，
也不要求已经满足碰撞的其他必要条件。
-/

@[expose] public section
namespace Erdos677.QuotientDecision
open Finset QuotientRead QuotientBudget

variable {m n k r : ℕ}

theorem detection (hk : 0 < k)
    (hb : scale k r * max (lcmInterval m k) (lcmInterval n k) < k * lcmInterval m k ^ r) :
    lcmInterval m k = lcmInterval n k ↔ ∀ x ∈ Ioc m (m + k), row m n k r x := by
  refine ⟨fun hc _ _ => necessary hc _, fun h => ?_⟩
  by_contra hc
  have hz : delta m n k ≠ 0 := by unfold delta; omega
  have hu : (delta m n k).natAbs ≤ max (lcmInterval m k) (lcmInterval n k) := by
    unfold delta; omega
  have ht := Nat.le_of_dvd (Nat.mul_pos (pos k r) (Int.natAbs_pos.mpr hz)) (aggregate hk h)
  exact hb.not_ge (ht.trans (Nat.mul_le_mul_left _ hu))

theorem three (hk : 0 < k) (hm : n + k ≤ m) :
    lcmInterval m k = lcmInterval n k ↔ ∀ x ∈ Ioc m (m + k), row m n k 3 x := by
  apply detection hk
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ hk)
  rcases le_total (lcmInterval m k) (lcmInterval n k) with h|h
  · rw [max_eq_right h]; exact QuotientCube.left hk hm
  rw [max_eq_left h]; exact QuotientCube.right hk (by omega)

theorem criterion (hk : 0 < k) (hm : n + k ≤ m) (hr : 3 ≤ r) :
    lcmInterval m k = lcmInterval n k ↔ ∀ x ∈ Ioc m (m + k), row m n k r x :=
  ⟨fun hc _ _ => necessary hc _,fun h => (three hk hm).mpr (QuotientMix.lower hk hr h)⟩

theorem witness (hk : 0 < k) (hm : n + k ≤ m) :
    lcmInterval m k ≠ lcmInterval n k ↔
      ∃ i ∈ Ioc 0 k, ¬ row m n k 3 (m + i) := by
  rw [ne_eq,three hk hm]
  push Not
  constructor
  · rintro ⟨x,hx,hf⟩
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact ⟨x-m,mem_Ioc.mpr (by omega),by rwa [Nat.add_sub_of_le hl.le]⟩
  rintro ⟨i,hi,hf⟩
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨m+i,mem_Ioc.mpr (by omega),hf⟩

theorem universal (hk : 0 < k) (hm : n + k ≤ m) :
    (∀ x ∈ Ioc m (m + k), row m n k 3 x) ↔ ∀ xs : List ℤ, passes m n k xs := by
  rw [← three hk hm]
  exact ⟨necessary, fun h => (three hk hm).mpr fun _ _ => h _⟩

end Erdos677.QuotientDecision
