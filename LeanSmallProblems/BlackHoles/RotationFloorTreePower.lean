module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # Binary multiplicity obstructs moment summability
The finite witnesses can overlap across levels. An arbitrary finite set of
old indices can be removed at a loss of at most half the multiplicity.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreePower
open Real Finset Filter Topology

theorem survivors {ι : Type*} [DecidableEq ι] {n : ℕ} {s a : Finset ι}
    (large : a.card ≤ n) (many : 2 ^ (n + 1) ≤ s.card) :
    2 ^ n ≤ (s \ a).card := by
  have bound : s.card ≤ (s \ a).card + a.card := card_le_card_sdiff_add_card
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_succ] at many
  omega

/-- The lower bound stays positive at K p = 1. -/
theorem mass {K C p : ℝ} (rate : K * p ≤ 1) (n : ℕ) :
    (2 : ℝ) ^ (-1 - C * p) ≤
      2 ^ n * ((2 : ℝ) ^ (-(K * (n + 1) + C))) ^ p := by
  rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← rpow_natCast, ← rpow_add (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right rate (show 0 ≤ (n : ℝ) + 1 by positivity)]

theorem remaining {ι : Type*} [DecidableEq ι] {g : ι → ℝ} {K C p : ℝ}
    (hp : 0 < p) (rate : K * p ≤ 1) {n : ℕ} {s a : Finset ι}
    (large : a.card ≤ n) (many : 2 ^ (n + 1) ≤ s.card)
    (hit : ∀ i ∈ s, (2 : ℝ) ^ (-(K * (n + 1) + C)) ≤ g i) :
    (2 : ℝ) ^ (-1 - C * p) ≤ ∑ i ∈ s \ a, g i ^ p := by
  have size : (2 : ℝ) ^ n ≤ (↑(s \ a).card : ℝ) := by
    exact_mod_cast survivors large many
  refine (mass (C := C) rate n).trans ?_
  refine (mul_le_mul_of_nonneg_right size (by positivity)).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => rpow_le_rpow (by positivity) (hit i (mem_sdiff.mp hi).1) hp.le

/-- Arbitrarily high witnessing levels suffice, without restrictions on how
their index sets intersect. -/
theorem obstruction {ι : Type*} {g : ι → ℝ} {K C p : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hp : 0 < p) (rate : K * p ≤ 1)
    (levels : ∀ L : ℕ, ∃ n ≥ L, ∃ s : Finset ι, 2 ^ n ≤ s.card ∧
      ∀ i ∈ s, (2 : ℝ) ^ (-(K * n + C)) ≤ g i) :
    ¬ Summable (fun i => g i ^ p) := by
  classical
  intro sum
  let T := ∑' i, g i ^ p
  have h : Tendsto (fun a : Finset ι => ∑ i ∈ a, g i ^ p) atTop (𝓝 T) := sum.hasSum
  have low : T - (2 : ℝ) ^ (-1 - C * p) < T := sub_lt_self _ (by positivity)
  obtain ⟨a, ha⟩ := (h.eventually (lt_mem_nhds low)).exists
  obtain ⟨n, hn, s, many, hit⟩ := levels (a.card + 1)
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.cast_succ] at hit
    have rem := remaining hp rate (show a.card ≤ n by omega) many hit
    have b := sum.sum_le_tsum (a ∪ (s \ a)) (fun i _ => rpow_nonneg (hg i) p)
    rw [sum_union disjoint_sdiff] at b
    change (∑ i ∈ a, g i ^ p) + (∑ i ∈ s \ a, g i ^ p) ≤ T at b
    change T - (2 : ℝ) ^ (-1 - C * p) < ∑ i ∈ a, g i ^ p at ha
    linarith

theorem binary {g : ℕ → ℝ} {C p : ℝ} (hg : ∀ i, 0 ≤ g i)
    (hp : 0 < p) (up : p ≤ 1 / 900)
    (levels : ∀ n : ℕ, ∃ s : Finset ℕ, 2 ^ n ≤ s.card ∧
      ∀ i ∈ s, (2 : ℝ) ^ (-(900 * (n : ℝ) + C)) ≤ g i) :
    ¬ Summable (fun i => g i ^ p) :=
  obstruction (K := 900) (C := C) hg hp (by linarith) fun L => ⟨L, le_rfl, levels L⟩

end RotationFloorTreePower
