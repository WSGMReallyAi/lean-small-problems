module
public import LeanSmallProblems.BlackHoles.RotationFloorPressureWord

/-! # Tree capacity and finite-level estimates at the pressure zero -/
@[expose] public section
noncomputable section
namespace RotationFloorCapacity
open Finset Real Filter Topology
open RotationFloorPressureWord

/-- The critical capacity grows linearly, including all internal levels. -/
theorem linear {z S : ℕ → ℝ} {c C a b : ℝ}
    (pa : 0 ≤ a) (pb : 0 ≤ b)
    (low : ∀ j, c ≤ z j) (high : ∀ j, z j ≤ C)
    (tree : ∀ n, a * (∑ i ∈ range (n + 1), z i) ≤ S n ∧
      S n ≤ b * (∑ i ∈ range (n + 1), z i)) (n : ℕ) :
    a * ((n + 1 : ℝ) * c) ≤ S n ∧ S n ≤ b * ((n + 1 : ℝ) * C) := by
  have l := sum_le_sum (s := range (n + 1)) fun i _ => low i
  have u := sum_le_sum (s := range (n + 1)) fun i _ => high i
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at l u
  exact ⟨(mul_le_mul_of_nonneg_left l pa).trans (tree n).1,
    (tree n).2.trans (mul_le_mul_of_nonneg_left u pb)⟩

/-- A fixed block configuration. At the critical exponent no estimate that
retains only the deepest level can replace the factor n+1. -/
theorem fixedBlocks {z S J : ℕ → ℝ} (d : ℕ → ℕ)
    {a b c C : ℝ} (pa : 0 < a) (pc : 0 < c) (pb : 0 ≤ b)
    (pos : ∀ s, 0 ≤ J s) (low : ∀ j, c ≤ z j) (high : ∀ j, z j ≤ C)
    (tree : ∀ s, a * J s * (∑ i ∈ range (d s + 1), z i) ≤ S s ∧
      S s ≤ b * J s * (∑ i ∈ range (d s + 1), z i)) :
    Summable S ↔ Summable (fun s => J s * (d s + 1 : ℝ)) := by
  have hh (s : ℕ) : (a * c) * (J s * (d s + 1 : ℝ)) ≤ S s ∧
      S s ≤ (b * C) * (J s * (d s + 1 : ℝ)) := by
    have l := sum_le_sum (s := range (d s + 1)) fun i _ => low i
    have u := sum_le_sum (s := range (d s + 1)) fun i _ => high i
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at l u
    have lo := (mul_le_mul_of_nonneg_left l (mul_nonneg pa.le (pos s))).trans (tree s).1
    have hi := (tree s).2.trans (mul_le_mul_of_nonneg_left u (mul_nonneg pb (pos s)))
    constructor <;> linarith
  have pj (s : ℕ) : 0 ≤ J s * (d s + 1 : ℝ) := mul_nonneg (pos s) (by positivity)
  constructor
  · intro sm
    apply (sm.mul_left (a * c)⁻¹).of_nonneg_of_le pj
    intro s
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos pa pc), mul_comm]
    exact (hh s).1
  · intro sm
    exact (sm.mul_left (b * C)).of_nonneg_of_le
      (fun s => (mul_nonneg (mul_pos pa pc).le (pj s)).trans (hh s).1) (fun s => (hh s).2)

theorem oldExample {S : ℕ → ℝ} {p c : ℝ} (hc : 0 < c)
    (hp : p ≤ 1 / 204)
    (low : ∀ s : ℕ, c * ((2 : ℝ) ^ (-(457 * s * p)) * 1024 ^ s) ≤ S s) :
    ¬ Summable S := by
  intro sm
  obtain ⟨s, h⟩ := (sm.tendsto_atTop_zero.eventually (gt_mem_nhds hc)).exists
  have hl : (1 : ℝ) ≤ (2 : ℝ) ^ (-(457 * s * p)) * 1024 ^ s := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add
      (by norm_num : (0 : ℝ) < 2)]
    apply Real.one_le_rpow (by norm_num)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact (not_lt_of_ge ((le_mul_of_one_le_right hc.le hl).trans (low s))) h

end RotationFloorCapacity
