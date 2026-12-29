module

public import LeanSmallProblems.Erdos677.Matrix
public import LeanSmallProblems.Erdos677.OrderLoss

/-!
# 删去整条对角线后的起点

只用全表大小，允许删去任意一条平行对角线或共同整除同一个小整数的各格。
-/

@[expose] public section
namespace Erdos677.StepFirst
open Finset Packets MatrixLaw OrderLoss
open Alignment.Sieve (common)

variable {x y k D M : ℕ} {R : Finset (ℕ × ℕ)}

lemma binom (y : ℕ) (hk : 1 ≤ k) : y + 1 ≤ (y + k).choose k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [← add_assoc, Nat.choose_succ_succ']
    exact ih.trans (Nat.le_add_right _ _)

theorem mass (hk : 2 ≤ k) (hs : budget x y k) :
    (y + k) * (y + 1) ≤ common y x k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [budget,prodI,prodI_eq_factorial_mul_choose,Nat.succ_sub_one,mul_left_comm] at hs
  have hh := Nat.le_of_mul_le_mul_left hs (Nat.factorial_pos n)
  exact (Nat.mul_le_mul_left _ (binom y (show 1 ≤ n by omega))).trans hh

lemma first (hk : 2 ≤ k) (hs : budget x y k)
    (hg : common y x k ≤ M * D) (hd : D < y + k) :
    y + 1 < M := by
  by_contra! h
  have hf := (mass hk hs).trans (hg.trans (Nat.mul_le_mul_right D h))
  nlinarith [Nat.mul_lt_mul_of_pos_left hd (Nat.succ_pos y)]

lemma firstGap (hk : 2 ≤ k) (hs : budget x y k)
    (hg : common y x k ≤ M * D) (hd : D ≤ y) :
    y + k < M := by
  by_contra! h
  have hf := (mass hk hs).trans (hg.trans (Nat.mul_le_mul h hd))
  nlinarith

lemma whole (x y k : ℕ) : (grid k).lcm (cell x y) = common y x k := by
  rw [grid,rectangle x y (Subset.refl _) (Subset.refl _),full,full,common,Nat.gcd_comm]

lemma cover (_hs : R ⊆ grid k) (hc : ∀ z ∈ grid k, z ∉ R → cell x y z ∣ D) :
    common y x k ∣ R.lcm (cell x y) * D := by
  rw [← whole]
  apply Finset.lcm_dvd
  intro z hz
  by_cases hr : z ∈ R
  · exact dvd_mul_of_dvd_left (dvd_lcm hr) _
  exact dvd_mul_of_dvd_right (hc z hz hr) _

theorem erase (hk : 2 ≤ k) (hs : budget x y k) (hr : R ⊆ grid k)
    (hd : 0 < D) (hl : D < y + k)
    (hc : ∀ z ∈ grid k, z ∉ R → cell x y z ∣ D) :
    y + 1 < R.lcm (cell x y) := by
  have hp : R.lcm (cell x y) ≠ 0 := lcm_ne_zero_iff.mpr fun z hz =>
    (Nat.gcd_pos_of_pos_left _ (Nat.add_pos_right x
      (mem_Ioc.mp (mem_product.mp (hr hz)).1).1)).ne'
  exact first hk hs (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hp) hd) (cover hr hc)) hl

theorem diagonal (hk : 2 ≤ k) (hxy : x + k ≤ y) (hs : budget x y k) :
    y + k < ((grid k).filter fun z => z.1 ≠ z.2).lcm (cell x y) := by
  let R := (grid k).filter fun z => z.1 ≠ z.2
  have hr : R ⊆ grid k := filter_subset _ _
  have hd : 0 < y - x := by omega
  have hc (z) (hz : z ∈ grid k) (hne : z ∉ R) : cell x y z ∣ y - x := by
    have he : z.1 = z.2 := by
      by_contra h
      exact hne (mem_filter.mpr ⟨hz,h⟩)
    unfold cell
    rw [he,show y - x = (y + z.2) - (x + z.2) by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hp := erase hk hs hr hd (by omega) hc
  exact firstGap hk hs (Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < R.lcm (cell x y)) hd)
    (cover hr hc)) (Nat.sub_le y x)

lemma same {u v : ℕ} (hi : u < R.lcm (cell x y)) (hj : v < R.lcm (cell x y))
    (h : ∀ z ∈ R, u ≡ v [MOD cell x y z]) : u = v := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hi hj
  rcases le_total u v with huv|hvu
  · exact Nat.modEq_of_dvd' huv (Finset.lcm_dvd fun z hz => (h z hz).dvd')
  · exact (Nat.modEq_of_dvd' hvu (Finset.lcm_dvd fun z hz => (h z hz).symm.dvd')).symm

/-- 任取一批幸存整除式。只要两个起点在模数内，连格子的精确值也不必预先要求。 -/
theorem recover {u v : ℕ} (hy : y < R.lcm (cell x y)) (hx : x ≤ y)
    (hv : v < R.lcm (cell x y)) (hu : u ≤ v)
    (h : ∀ z ∈ R, cell x y z ∣ u + z.1 ∧ cell x y z ∣ v + z.2) :
    u = x ∧ v = y := by
  constructor
  · apply same (hu.trans_lt hv) (hx.trans_lt hy)
    intro z hz
    exact Nat.ModEq.add_right_cancel' z.1 ((h z hz).1.modEq_zero_nat.trans
      (Nat.gcd_dvd_left _ _).modEq_zero_nat.symm)
  · apply same hv hy
    intro z hz
    exact Nat.ModEq.add_right_cancel' z.2 ((h z hz).2.modEq_zero_nat.trans
      (Nat.gcd_dvd_right _ _).modEq_zero_nat.symm)

end Erdos677.StepFirst
