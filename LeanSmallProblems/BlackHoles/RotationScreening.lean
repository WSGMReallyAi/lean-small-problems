module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Strong coupling tests for the reduced energy with prescribed axis jumps -/
@[expose] public section
noncomputable section
namespace RotationScreening
open Real Filter Topology

/-- A rectangular path closes in the electromagnetic plane and carries the twist jump. -/
theorem rectangle (Q J : ℝ) :
    (-Q + 2 * Q + 1 - 1 = Q) ∧
    (-4 * J + 4 * (0 * (2 * Q) + (2 * J) * 1 + 0 * (-1)) = 4 * J) := by
  constructor <;> ring

/-- On a horizontal segment we lift Y at slope 4 ψ. -/
theorem horizontal (p u dx : ℝ) :
    4 * p * dx - 4 * p * dx = 0 ∧ (u + 4 * p * dx) - u = 4 * p * dx := by
  constructor <;> ring

def cut (s r : ℝ) := 2 * log (1 + s / r)

theorem radial {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (cut s) (-2 * s / (r * (r + s))) r := by
  have h := (((hasDerivAt_const r s).div (hasDerivAt_id' r) hr.ne').const_add 1).log
    (by positivity : 1 + s / r ≠ 0)
  convert h.const_mul 2 using 1 <;> first | rfl | (simp only [Pi.div_apply]; field_simp; ring)

theorem cancel {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    exp (-cut s r) / r ^ 2 = 1 / (r + s) ^ 2 := by
  rw [cut, exp_neg, two_mul, exp_add, exp_log (by positivity : 0 < 1 + s / r)]
  field_simp

theorem radial_cost {s r h : ℝ} (hs : 0 < s) (hh : 0 < h) (hr : h < r) :
    r * (r - h) * ((-2 * s / (r * (r + s))) / s) ^ 2 ≤ 4 / (r + s) ^ 2 := by
  have hp := hh.trans hr
  field_simp
  linarith

theorem budget {s h a b c : ℝ} (hs : 0 < s) (hh : 0 < h)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a / (h + s) + b * s / s ^ 2 + c / (h + s) ≤ (a + b + c) / s := by
  rw [add_div, add_div, show b * s / s ^ 2 = b / s by field_simp]
  exact add_le_add (add_le_add (by gcongr; linarith) le_rfl) (by gcongr; linarith)

/-- Either the scalar/gravity cost is already large, or use the trace estimate. -/
theorem charge_bound {E R B q K : ℝ} (he : 0 ≤ E) (hr : 0 < R) (hb : 0 < B)
    (hq : 0 ≤ q) (hk : 0 ≤ K) (hR : B * q ≤ R)
    (small : 64 * B ^ 2 * E ≤ R → q ^ 2 ≤ K * R * E) :
    q ^ 2 ≤ (64 + K) * R * E := by
  by_cases h : 64 * B ^ 2 * E ≤ R
  · nlinarith [small h, mul_nonneg hr.le he]
  have h1 := pow_le_pow_left₀ (mul_nonneg hb.le hq) hR 2
  have h2 := mul_le_mul_of_nonneg_left (le_of_not_ge h) hr.le
  have h3 : q ^ 2 ≤ 64 * R * E := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hk hr.le) he]

theorem squeeze {m : ℝ → ℝ} {b C : ℝ}
    (h : ∀ s, 1 ≤ s → b ≤ m s ∧ m s ≤ b + C / s) :
    Tendsto m atTop (𝓝 b) := by
  have ht : Tendsto (fun s : ℝ => b + C / s) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add ((tendsto_const_nhds (x := C)).div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((eventually_ge_atTop 1).mono fun s hs => (h s hs).1)
    ((eventually_ge_atTop 1).mono fun s hs => (h s hs).2)

/-- A fixed higher-energy critical point cannot minimize beyond this threshold. -/
theorem separate {s C b m e : ℝ} (hs : 0 < s) (h : m ≤ b + C / s)
    (hg : b < e) (ht : C / (e - b) < s) : m < e := by
  rw [div_lt_iff₀ (sub_pos.mpr hg)] at ht
  have h1 : C / s < e - b := (div_lt_iff₀ hs).mpr (by linarith)
  linarith

/-- A uniform upper estimate and positive obstructions on bounded sublevels
characterize all sequences, even when the weakest row changes with the index. -/
theorem escape {m b : ℕ → ℝ} {C : ℝ} (hn : ∀ j, 0 ≤ m j)
    (hu : ∀ j, 1 ≤ b j → m j ≤ C / b j)
    (hl : ∀ L : ℝ, ∃ c > 0, ∀ j, b j ≤ L → c ≤ m j) :
    Tendsto m atTop (𝓝 0) ↔ Tendsto b atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop.2 fun L => ?_
    obtain ⟨c,hc,hb⟩ := hl L
    filter_upwards [h.eventually (gt_mem_nhds hc)] with j hj
    exact (lt_of_not_ge fun he => (not_le_of_gt hj) (hb j he)).le
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop h) (Eventually.of_forall hn)
      ((h.eventually (eventually_ge_atTop 1)).mono fun j hj => hu j hj)

theorem every_row {ι : Type*} [Finite ι] (b : ℕ → ℝ) (a : ι → ℕ → ℝ)
    (h : ∀ j L, L ≤ b j ↔ ∀ i, L ≤ a i j) :
    Tendsto b atTop atTop ↔ ∀ i, Tendsto (a i) atTop atTop := by
  constructor
  · intro hb i
    refine tendsto_atTop.2 fun L => ?_
    filter_upwards [hb.eventually (eventually_ge_atTop L)] with j hj
    exact (h j L).mp hj i
  · intro ha
    refine tendsto_atTop.2 fun L => ?_
    simp_rw [h]
    exact eventually_all.mpr fun i => (ha i).eventually (eventually_ge_atTop L)

end RotationScreening
