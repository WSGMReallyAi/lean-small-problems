module
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

/-! # Power summability from scale-dependent block comparisons
See notes/rotation-rate.md. For a fixed p > 0 take c i = θᵢ ^ p.
S l r measures the sum of the p - powers of normalized gaps when
the block [l, r) is run from its own initial vertex.
-/
@[expose] public section
noncomputable section
namespace RotationFloorPower

structure Blocks (S : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (b q Q : ℝ) : Prop where
  pos : ∀ i, 0 < c i
  base : 0 < b
  localRate : 0 ≤ q
  small : 2 * b + q ≤ 1
  globalRate : 0 ≤ Q
  strict : Q < 1
  empty : ∀ l, S l l = 0
  splitSmall : ∀ l r i t, l ≤ i → i < r → 0 < t → t ≤ b →
    (∀ j, l ≤ j → j < r → c j ≤ t) → t ^ 2 < c i →
    S l r ≤ S l i + t ^ 2 + q * S (i + 1) r
  splitLarge : ∀ l r i, l ≤ i → i < r → b < c i →
    S l r ≤ S l i + 1 + Q * S (i + 1) r

variable {S : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {b q Q : ℝ}

/-- First index above the chosen threshold. -/
theorem first {l r : ℕ} {u : ℝ}
    (hit : ∃ i, l ≤ i ∧ i < r ∧ u < c i) :
    ∃ i, l ≤ i ∧ i < r ∧ u < c i ∧ ∀ j, l ≤ j → j < i → c j ≤ u := by
  classical
  obtain ⟨a, d, e⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit, a, d, e, ?_⟩
  intro j hj ji
  exact le_of_not_gt (fun h => Nat.find_min hit ji ⟨hj, ji.trans d, h⟩)

/-- Reset the scale to the maximum drop in the current finite block.
The part preceding the first marked step has squared scale. -/
theorem localBound (B : Blocks S c b q Q) {l r : ℕ} (lr : l ≤ r)
    {u : ℝ} (pu : 0 ≤ u) (ub : u ≤ b)
    (all : ∀ j, l ≤ j → j < r → c j ≤ u) : S l r ≤ u := by
  by_cases eq : l = r
  · rw [eq, B.empty]
    exact pu
  have ne : (Finset.Ico l r).Nonempty :=
    ⟨l, Finset.mem_Ico.mpr ⟨le_rfl, lr.lt_of_ne eq⟩⟩
  obtain ⟨k, hk, maximal⟩ := Finset.exists_max_image _ c ne
  obtain ⟨lk, kr⟩ := Finset.mem_Ico.mp hk
  have pk := B.pos k
  have ku := all k lk kr
  have kb := ku.trans ub
  have k2 : c k ^ 2 < c k := by nlinarith [B.small, B.localRate]
  obtain ⟨i, li, ir, mark, left⟩ := first (c := c) (u := c k ^ 2)
    (show ∃ i, l ≤ i ∧ i < r ∧ c k ^ 2 < c i from ⟨k, lk, kr, k2⟩)
  have mx : ∀ j, l ≤ j → j < r → c j ≤ c k :=
    fun j a d => maximal j (Finset.mem_Ico.mpr ⟨a, d⟩)
  have x := localBound B li (sq_nonneg _) (k2.le.trans kb) left
  have y := localBound B (show i + 1 ≤ r by omega) pk.le kb
    (fun j a d => mx j (by omega) d)
  have z := B.splitSmall l r i (c k) li ir pk kb mx mark
  have kq : 2 * c k + q ≤ 1 := by linarith [B.small]
  nlinarith only [x, z, ku, mul_le_mul_of_nonneg_left y B.localRate,
    mul_le_mul_of_nonneg_right kq pk.le]
termination_by r - l
decreasing_by all_goals omega

theorem globalBound (B : Blocks S c b q Q) {l r : ℕ} (lr : l ≤ r) :
    S l r ≤ (b + 1) / (1 - Q) := by
  have pos : 0 < 1 - Q := sub_pos.mpr B.strict
  by_cases e : ∃ i, l ≤ i ∧ i < r ∧ b < c i
  · obtain ⟨i, li, ir, mark, left⟩ := first e
    have x := localBound B li B.base.le le_rfl left
    have y := globalBound B (show i + 1 ≤ r by omega)
    have z := B.splitLarge l r i li ir mark
    linarith only [x, z, mul_le_mul_of_nonneg_left y B.globalRate,
      div_mul_cancel₀ (b + 1) pos.ne']
  · push Not at e
    apply (localBound B lr B.base.le le_rfl e).trans
    rw [le_div_iff₀ pos]
    nlinarith [mul_nonneg B.base.le B.globalRate]
termination_by r - l
decreasing_by omega

theorem summable (B : Blocks S c b q Q) {g : ℕ → ℝ} (nonneg : ∀ i, 0 ≤ g i)
    (sums : ∀ r, ∑ i ∈ Finset.range r, g i = S 0 r) :
    Summable g := by
  apply summable_of_sum_range_le (c := (b + 1) / (1 - Q)) nonneg
  intro n
  rw [sums]
  exact globalBound B (Nat.zero_le n)

open Finset

/-- Local data for the normalized p-th power gap at j as viewed from l.
A transfer cannot enlarge it. The two stronger estimates are only
required at a marked angle. -/
structure Transfers (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (b q Q : ℝ) : Prop where
  pos : ∀ i, 0 < c i
  base : 0 < b
  localRate : 0 ≤ q
  small : 2 * b + q ≤ 1
  globalRate : 0 ≤ Q
  strict : Q < 1
  nonneg : ∀ i j, i ≤ j → 0 ≤ g i j
  unit : ∀ i, g i i ≤ 1
  short : ∀ i, c i ≤ b → g i i ≤ c i ^ 2
  weak : ∀ i j, i < j → g i j ≤ g (i + 1) j
  large : ∀ i j, i < j → b < c i → g i j ≤ Q * g (i + 1) j
  marked : ∀ i j t, i < j → 0 < t → t ≤ b →
    (∀ k, i ≤ k → k ≤ j → c k ≤ t) → t ^ 2 < c i → g i j ≤ q * g (i + 1) j

variable {g : ℕ → ℕ → ℝ}

theorem skip (T : Transfers g c b q Q) {l i j : ℕ} (li : l ≤ i) (ij : i ≤ j) :
    g l j ≤ g i j := by
  induction i, li using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact (ih (by omega)).trans (T.weak i j ij)

theorem decompose (T : Transfers g c b q Q) {l i r : ℕ} (li : l ≤ i) (ir : i < r)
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

/-- Summability of the initial row follows from single-step estimates.
No lower bound on any of the angles, or rate of decay, is assumed. -/
theorem allGaps (T : Transfers g c b q Q) : Summable (g 0) := by
  let S := fun l r => ∑ j ∈ Ico l r, g l j
  have B : Blocks S c b q Q := by
    refine ⟨T.pos, T.base, T.localRate, T.small, T.globalRate, T.strict,
      fun l => by simp [S], ?_, ?_⟩
    · intro l r i t li ir pt tb bound mark
      have h := bound i li ir
      exact decompose T li ir ((T.short i (h.trans tb)).trans
        (pow_le_pow_left₀ (T.pos i).le h _)) fun j ij jr =>
          T.marked i j t ij pt tb (fun k a e => bound k (li.trans a) (e.trans_lt jr)) mark
    · intro l r i li ir mark
      exact decompose T li ir (T.unit i) fun j ij _ => T.large i j ij mark
  exact summable B (fun j => T.nonneg 0 j (Nat.zero_le j)) (by simp [S])

end RotationFloorPower
