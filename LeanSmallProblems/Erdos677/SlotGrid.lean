module

public import LeanSmallProblems.Erdos677.SlotStop
public import LeanSmallProblems.Erdos677.StepFirst

/-!
# 删除对角线和最小保留模数

单用全表大小，两个起点在最小模数下已经是首次代表。
-/

@[expose] public section
namespace Erdos677.SlotGrid
open Finset Packets MatrixLaw OrderLoss SlotCore
open Alignment.Sieve (common)

variable {x y k : ℕ} {R : Finset (ℕ × ℕ)}

lemma pos (x y k : ℕ) : 0 < common y x k :=
  Nat.gcd_pos_of_pos_left _ (lcmInterval_pos y k)

lemma retain (hxy : x < y) (hr : R ⊆ grid k)
    (hc : ∀ z ∈ grid k, z ∉ R → cell x y z ∣ y - x) :
    keep (common y x k) (y - x) ∣ R.lcm (cell x y) := by
  have hp : 0 < R.lcm (cell x y) := by
    apply Nat.pos_of_dvd_of_pos _ (pos x y k)
    rw [← StepFirst.whole]
    exact Finset.lcm_dvd fun _ hz => dvd_lcm (hr hz)
  rw [join (pos x y k) hp (by omega),← StepFirst.whole]
  apply Finset.lcm_dvd
  intro z hz
  by_cases he : z ∈ R
  · exact (dvd_lcm he).trans (Nat.dvd_lcm_left _ _)
  · exact (hc z hz he).trans (Nat.dvd_lcm_right _ _)

theorem diagonal (hxy : x < y) (k : ℕ) :
    keep (common y x k) (y - x) ∣ ((grid k).filter fun z => z.1 ≠ z.2).lcm (cell x y) := by
  apply retain hxy (filter_subset _ _)
  intro z hz he
  have h : z.1 = z.2 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hz,h⟩)
  unfold cell
  rw [h,show y - x = (y + z.2) - (x + z.2) by omega]
  exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

theorem first (hk : 2 ≤ k) (hxy : x < y) (hs : budget x y k) :
    y + k < keep (common y x k) (y - x) :=
  StepFirst.firstGap hk hs (Nat.le_of_dvd
    (Nat.mul_pos (positive (pos x y k) _) (by omega : 0 < y - x))
    (bound (pos x y k) (by omega))) (Nat.sub_le _ _)

end Erdos677.SlotGrid
