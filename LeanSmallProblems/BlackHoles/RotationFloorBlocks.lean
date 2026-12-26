module
public import LeanSmallProblems.BlackHoles.RotationFloorPower

/-! # Summation with a fixed but arbitrarily small relative loss
At power p, c i = dᵢ ^ p, a = η ^ p. The threshold b may depend on p.
See notes/rotation-trace.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorBlocks
open Finset

structure Control (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (a b q Q : ℝ) : Prop where
  pos : ∀ i, 0 < c i
  base : 0 < b
  factor : 0 < a
  localRate : 0 ≤ q
  small : 2 * a + q ≤ 1
  globalRate : 0 ≤ Q
  strict : Q < 1
  nonneg : ∀ i j, i ≤ j → 0 ≤ g i j
  unit : ∀ i, g i i ≤ 1
  short : ∀ i, c i ≤ b → g i i ≤ a * c i
  weak : ∀ i j, i < j → g i j ≤ g (i + 1) j
  large : ∀ i j, i < j → b < c i → g i j ≤ Q * g (i + 1) j
  marked : ∀ i j t, i < j → 0 < t → t ≤ b →
    (∀ k, i ≤ k → k ≤ j → c k ≤ t) → a * t < c i → g i j ≤ q * g (i + 1) j

variable {g : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {a b q Q : ℝ}

theorem skip (T : Control g c a b q Q) {l i j : ℕ} (li : l ≤ i) (ij : i ≤ j) :
    g l j ≤ g i j := by
  induction i, li using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact (ih (by omega)).trans (T.weak i j ij)

theorem decompose (T : Control g c a b q Q) {l i r : ℕ} (li : l ≤ i) (ir : i < r)
    {A C : ℝ} (point : g i i ≤ A)
    (tail : ∀ j, i < j → j < r → g i j ≤ C * g (i + 1) j) :
    ∑ j ∈ Ico l r, g l j ≤ (∑ j ∈ Ico l i, g l j) + A +
      C * ∑ j ∈ Ico (i + 1) r, g (i + 1) j := by
  rw [← sum_Ico_consecutive _ (show l ≤ i + 1 by omega) ir,
    ← sum_Ico_consecutive _ li (Nat.le_succ i), mul_sum]
  rw [show Ico i i.succ = {i} by ext j; simp, sum_singleton]
  refine add_le_add (add_le_add le_rfl ((skip T li le_rfl).trans point))
    (sum_le_sum fun j hj => ?_)
  obtain ⟨p, d⟩ := mem_Ico.mp hj
  exact (skip T li (by omega)).trans (tail j p d)

def total (g : ℕ → ℕ → ℝ) (l r : ℕ) : ℝ := ∑ j ∈ Ico l r, g l j

/-- Use the actual maximum as the scale in each block. -/
theorem localBound (T : Control g c a b q Q) {l r : ℕ} (lr : l ≤ r)
    {u : ℝ} (pu : 0 ≤ u) (ub : u ≤ b)
    (all : ∀ j, l ≤ j → j < r → c j ≤ u) : total g l r ≤ u := by
  by_cases eq : l = r
  · simpa [total, eq] using pu
  have ne : (Ico l r).Nonempty :=
    ⟨l, mem_Ico.mpr ⟨le_rfl, lr.lt_of_ne eq⟩⟩
  obtain ⟨k, hk, maximal⟩ := exists_max_image _ c ne
  obtain ⟨lk, kr⟩ := mem_Ico.mp hk
  have pk := T.pos k
  have ku := all k lk kr
  have kb := ku.trans ub
  have k2 : a * c k < c k := by nlinarith [T.small, T.localRate]
  obtain ⟨i, li, ir, mark, left⟩ := RotationFloorPower.first
    (show ∃ i, l ≤ i ∧ i < r ∧ a * c k < c i from ⟨k, lk, kr, k2⟩)
  have mx : ∀ j, l ≤ j → j < r → c j ≤ c k :=
    fun j x y => maximal j (mem_Ico.mpr ⟨x, y⟩)
  have x := localBound T li (mul_pos T.factor pk).le (k2.le.trans kb) left
  have y := localBound T (show i + 1 ≤ r by omega) pk.le kb
    (fun j h d => mx j (by omega) d)
  have z := decompose (C := q) T li ir
    ((T.short i ((mx i li ir).trans kb)).trans
      (mul_le_mul_of_nonneg_left (mx i li ir) T.factor.le))
    (fun j ij jr => T.marked i j (c k) ij pk kb
      (fun v h e => mx v (li.trans h) (e.trans_lt jr)) mark)
  unfold total at *
  nlinarith only [x, z, ku, mul_le_mul_of_nonneg_left y T.localRate,
    mul_le_mul_of_nonneg_right T.small pk.le]
termination_by r - l
decreasing_by all_goals omega

theorem bound (T : Control g c a b q Q) {l r : ℕ} (lr : l ≤ r) :
    total g l r ≤ (b + 1) / (1 - Q) := by
  have pos : 0 < 1 - Q := sub_pos.mpr T.strict
  by_cases e : ∃ i, l ≤ i ∧ i < r ∧ b < c i
  · obtain ⟨i, li, ir, mark, left⟩ := RotationFloorPower.first e
    have x := localBound T li T.base.le le_rfl left
    have y := bound T (show i + 1 ≤ r by omega)
    have z := decompose (C := Q) T li ir (T.unit i) (fun j ij _ => T.large i j ij mark)
    unfold total at *
    linarith only [x, z, mul_le_mul_of_nonneg_left y T.globalRate,
      div_mul_cancel₀ (b + 1) pos.ne']
  · push Not at e
    apply (localBound T lr T.base.le le_rfl e).trans
    rw [le_div_iff₀ pos]
    nlinarith [mul_nonneg T.base.le T.globalRate]
termination_by r - l
decreasing_by omega

theorem summable (T : Control g c a b q Q) : Summable (g 0) := by
  apply summable_of_sum_range_le (c := (b + 1) / (1 - Q))
    (fun j => T.nonneg 0 j (Nat.zero_le j))
  intro r
  simpa [total] using bound T (Nat.zero_le r)

end RotationFloorBlocks
