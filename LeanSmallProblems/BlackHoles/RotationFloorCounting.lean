module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Counting gaps at exponential thresholds

We count a nonnegative sequence in arbitrary finite prefixes. The constants
are uniform in the prefix length. No bound on the sequence, no ordering and
no assumptions about the physical origin of the gaps are required.
-/
@[expose] public section
noncomputable section
namespace RotationFloorCounting
open Real Finset Filter Topology

/-- Number of gaps at least exp(-n) among the first t entries. -/
def count (g : ℕ → ℝ) (n t : ℕ) : ℝ :=
  ((range t).filter (fun i => exp (-(n : ℝ)) ≤ g i)).card

/-- The contribution of one gap at one threshold. -/
def cost (p x : ℝ) (n : ℕ) : ℝ :=
  if exp (-(n : ℝ)) ≤ x then exp (-(n : ℝ) * p) else 0

theorem nonneg (p x : ℝ) (n : ℕ) : 0 ≤ cost p x n := by
  unfold cost
  split <;> positivity

theorem prefixCost (g : ℕ → ℝ) (p : ℝ) (n t : ℕ) :
    ∑ i ∈ range t, cost p (g i) n = count g n t * exp (-(n : ℝ) * p) := by
  simp only [cost, count, ← Finset.sum_filter, sum_const, nsmul_eq_mul]

theorem row {p : ℝ} (hp : 0 < p) (x : ℝ) : Summable (cost p x) := by
  refine (RotationFloorShells.geometric hp).of_nonneg_of_le (nonneg p x) ?_
  intro n
  unfold cost
  split
  · exact le_rfl
  · exact (exp_pos _).le

/-- The first nonzero cost is at the ceiling of -log x. -/
theorem first {x : ℝ} (hx : 0 < x) (n : ℕ) :
    exp (-(n : ℝ)) ≤ x ↔ ⌈-log x⌉₊ ≤ n := by
  rw [← le_log_iff_exp_le hx, Nat.ceil_le]
  constructor <;> intro h <;> linarith

theorem rowValue {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    ∑' n, cost p x n =
      exp (-(⌈-log x⌉₊ : ℝ) * p) * ∑' n : ℕ, exp (-(n : ℝ) * p) := by
  let k := ⌈-log x⌉₊
  have init : ∑ i ∈ range k, cost p x i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    exact ite_eq_right (mt (first hx i).mp (not_le.mpr (mem_range.mp hi)))
  rw [← (row hp x).sum_add_tsum_nat_add k, init, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold cost
  rw [ite_eq_left ((first hx _).mpr (Nat.le_add_left k n)), ← exp_add, Nat.cast_add]
  unfold k
  congr 1
  ring

theorem upper {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    ∑' n, cost p x n ≤ x ^ p * ∑' n : ℕ, exp (-(n : ℝ) * p) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [cost, (exp_pos _).not_ge, zero_rpow hp.ne']
  rw [rowValue hp h, exp_mul]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (exp_pos _).le ((first h _).mpr le_rfl) hp.le)
    (tsum_nonneg fun _ => (exp_pos _).le)

theorem lower {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (ux : x ≤ 1) :
    x ^ p ≤ exp p * ∑' n, cost p x n := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [zero_rpow hp.ne']
    exact mul_nonneg (exp_pos _).le (tsum_nonneg (nonneg _ _))
  let k := ⌈-log x⌉₊
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((row hp x).le_tsum k (fun n _ => nonneg _ _ _)) (exp_pos _).le)
  have hcost : cost p x k = exp (-(k : ℝ) * p) := ite_eq_left ((first h _).mpr le_rfl)
  rw [hcost, ← exp_add, ← Real.exp_log h, ← exp_mul, exp_le_exp]
  have slope : (k : ℝ) < -log x + 1 :=
    Nat.ceil_lt_add_one (neg_nonneg.mpr (log_nonpos h.le ux))
  nlinarith only [mul_le_mul_of_nonneg_right slope.le hp.le]

theorem rows {g : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hg : ∀ i, 0 ≤ g i) :
    Summable (fun i => g i ^ p) ↔ Summable (fun i => ∑' n, cost p (g i) n) := by
  constructor
  · intro s
    exact (s.mul_right _).of_nonneg_of_le
      (fun _ => tsum_nonneg (nonneg _ _)) (fun i => upper hp (hg i))
  intro s
  have ev : ∀ᶠ i in atTop, (∑' n, cost p (g i) n) < 1 :=
    s.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k, hk⟩ := eventually_atTop.mp ev
  apply (summable_nat_add_iff k).mp
  refine ((summable_nat_add_iff k).mpr (s.mul_left (exp p))).of_nonneg_of_le
    (fun i => rpow_nonneg (hg _) p) ?_
  intro i
  apply lower hp (hg _)
  by_contra! big
  have h := (row hp (g (i + k))).le_tsum 0 (fun n _ => nonneg _ _ _)
  have eq : cost p (g (i + k)) 0 = 1 := by simp [cost, big.le]
  rw [eq] at h
  exact (hk _ (Nat.le_add_left k i)).not_ge h

/-- Add all threshold costs by levels after summing by gap. -/
theorem swapCosts {g : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hg : ∀ i, 0 ≤ g i) :
    Summable (fun i => g i ^ p) ↔
      (∀ n, Summable fun i => cost p (g i) n) ∧
        Summable fun n => ∑' i, cost p (g i) n := by
  let F (z : ℕ × ℕ) := cost p (g z.1) z.2
  have hF : 0 ≤ F := fun z => nonneg p (g z.1) z.2
  let G (z : ℕ × ℕ) := cost p (g z.2) z.1
  have hG : 0 ≤ G := fun z => nonneg p (g z.2) z.1
  have left : ∀ i, Summable fun n => F (i, n) := fun i => row hp (g i)
  have help := (summable_prod_of_nonneg hF).trans (and_iff_right left)
  have swap : Summable G ↔ Summable F := (Equiv.prodComm ℕ ℕ).summable_iff (f := F)
  exact ((rows hp hg).trans help.symm).trans (swap.symm.trans (summable_prod_of_nonneg hG))

/-- The critical case is exact. A single summable sequence must dominate
the weighted counts at every prefix length. -/
theorem weighted {g : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hg : ∀ i, 0 ≤ g i) :
    Summable (fun i => g i ^ p) ↔
      ∃ S : ℕ → ℝ, Summable S ∧
        ∀ n t : ℕ, count g n t * exp (-(n : ℝ) * p) ≤ S n := by
  refine (swapCosts hp hg).trans ?_
  constructor
  · rintro ⟨a, b⟩
    refine ⟨_, b, fun n t => ?_⟩
    rw [← prefixCost]
    exact (a n).sum_le_tsum (range t) (fun i _ => nonneg p (g i) n)
  rintro ⟨S, s, bound⟩
  have colsPos : ∀ n i : ℕ, 0 ≤ cost p (g i) n := fun n i => nonneg p (g i) n
  have cols : ∀ n : ℕ, Summable fun i => cost p (g i) n := by
    intro n
    apply summable_of_sum_range_le (colsPos n) (c := S n)
    intro t
    exact (prefixCost g p n t).le.trans (bound n t)
  refine ⟨cols, s.of_nonneg_of_le (fun n => tsum_nonneg (colsPos n)) ?_⟩
  intro n
  apply Real.tsum_le_of_sum_range_le (colsPos n)
  intro t
  exact (prefixCost g p n t).le.trans (bound n t)

/-- Markov's bound at each threshold, with the same exponent as the moment. -/
theorem markov {g : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hg : ∀ i, 0 ≤ g i)
    (s : Summable fun i => g i ^ p) (n t : ℕ) :
    count g n t ≤ (∑' i, g i ^ p) * exp (p * n) := by
  apply le_of_mul_le_mul_right _ (exp_pos (-(n : ℝ) * p))
  rw [mul_assoc, ← exp_add, show p * n + -(n : ℝ) * p = 0 by ring, exp_zero, mul_one,
    ← prefixCost]
  refine le_trans (sum_le_sum (s := range t) ?_) (s.sum_le_tsum _ (fun i _ =>
    rpow_nonneg (hg i) p))
  intro i _
  unfold cost
  split
  next h =>
    rw [exp_mul]
    exact rpow_le_rpow (exp_pos _).le h hp.le
  next => exact rpow_nonneg (hg i) p

/-- A count exponent a suffices for every larger positive moment p. -/
theorem above {g : ℕ → ℝ} {a C p : ℝ} (hp : 0 < p) (lt : a < p)
    (hg : ∀ i, 0 ≤ g i) (bd : ∀ n t : ℕ, count g n t ≤ C * exp (a * n)) :
    Summable (fun i => g i ^ p) := by
  apply (weighted hp hg).mpr
  refine ⟨_, (RotationFloorShells.geometric (sub_pos.mpr lt)).mul_left C, fun n t => ?_⟩
  refine (mul_le_mul_of_nonneg_right (bd n t) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- All positive moments are finite exactly for subexponential counts. -/
theorem allPowersIff {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∀ p : ℝ, 0 < p → Summable (fun i => g i ^ p)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n t : ℕ, count g n t ≤ C * exp (ε * n) := by
  constructor
  · exact fun h p hp => ⟨_, markov hp hg (h p hp)⟩
  intro counts p hp
  obtain ⟨_, bd⟩ := counts (p / 2) (half_pos hp)
  exact above hp (half_lt_self hp) hg bd

end RotationFloorCounting
