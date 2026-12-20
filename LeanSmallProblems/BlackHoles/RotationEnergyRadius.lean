module
public import LeanSmallProblems.BlackHoles.RotationSeries

/-! # A numerical radius from scalar potentials
The input is a one-step estimate for finite partial sums, not a bound on
the infinite series. The index n in the last theorems denotes order n+1.
See notes/rotation-energy.md for the derivation from the field equations. -/
@[expose] public section
noncomputable section
namespace RotationEnergyRadius
open Finset

def em (s : ℝ) := 1 + 2 * s
def twist (s : ℝ) := 1 + 8 * s + 4 * s ^ 2
def weight (s : ℝ) := 1 / (1 - 2 * s)
def maxwell (s : ℝ) := 2 * (6 * s * em s + weight s * twist s * em s - 1)

/-- A majorant before deleting constant and linear terms. -/
def total (s : ℝ) :=
  4 * weight s * em s ^ 2 + weight s * twist s ^ 2 + maxwell s +
  6 * s * twist s + 10 * s * (1 + s) + 7 * (2 * s + s ^ 2) + 16 * s ^ 2 +
  s * maxwell s

def tail (s : ℝ) := total s - 5 - 108 * s

theorem exact_tail (s : ℝ) (hs : s < 1 / 2) :
    tail s = s ^ 2 * (401 - 66 * s - 64 * s ^ 2) / (1 - 2 * s) := by
  have hh : 0 < 1 - 2 * s := by linarith
  unfold tail total maxwell em twist weight
  field_simp
  ring

theorem tail_bound {s : ℝ} (_hs : 0 ≤ s) (ht : s ≤ 1 / 100) :
    tail s ≤ 410 * s ^ 2 := by
  rw [exact_tail s (by linarith), div_le_iff₀ (by linarith : 0 < 1 - 2 * s)]
  have h : 401 - 66 * s - 64 * s ^ 2 ≤ 410 * (1 - 2 * s) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg s)]

/-- B is the square of the product of the coupling and background bounds.
q is the initial Euclidean charge norm and d controls the magnetic potential. -/
def cap (B : ℝ) := 1 / (820 * B)
def radius (q d B : ℝ) := q / (1640 * B * (1 + 30 * B) * d)

variable {q d B r : ℝ} {c : ℕ → ℝ}

theorem positive (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) : 0 < radius q d B := by
  have : 0 < B := by linarith
  unfold radius
  positivity

theorem step (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) (hr : r ≤ radius q d B)
    {s : ℝ} (hs : 0 ≤ s) (hc : s ≤ cap B) :
    (1 + 30 * B) * d * r / q + B * tail s ≤ cap B := by
  have hb : 0 < B := by linarith
  have h1 : cap B ≤ 1 / 100 := by
    unfold cap
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 := mul_le_mul_of_nonneg_left ((tail_bound hs (hc.trans h1)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hc 2) (by norm_num))) hb.le
  have h3 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (show 0 ≤ (1 + 30 * B) * d by positivity)) hq.le
  refine (add_le_add h3 h2).trans_eq ?_
  unfold cap radius
  field_simp
  ring

def Recursion (c : ℕ → ℝ) (q d B r : ℝ) : Prop :=
  ∀ N : ℕ, (∑ n ∈ range N, c n) ≤ cap B →
    ∑ n ∈ range (N + 1), c n ≤
      (1 + 30 * B) * d * r / q + B * tail (∑ n ∈ range N, c n)

theorem partial_bound (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) (hr : r ≤ radius q d B)
    (hc : ∀ n, 0 ≤ c n) (h : Recursion c q d B r) (N : ℕ) :
    ∑ n ∈ range N, c n ≤ cap B := by
  induction N with
  | zero =>
    have : 0 < B := by linarith
    rw [sum_range_zero]
    unfold cap
    positivity
  | succ n ih => exact (h n ih).trans (step hq hd hB hr (sum_nonneg fun j _ => hc j) ih)

theorem majorant (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) (hr : r ≤ radius q d B)
    (hc : ∀ n, 0 ≤ c n) (h : Recursion c q d B r) :
    Summable c ∧ ∑' n, c n ≤ cap B := by
  have ht := partial_bound hq hd hB hr hc h
  have hs := summable_of_sum_range_le hc ht
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall ht)⟩

/-- Uniform in space: u n can be the value of a coefficient at any point,
in any finite-dimensional target. w is a spatial weight. -/
theorem series {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hq : 0 < q) (hd : 0 < d) (hB : 4 ≤ B) (hr : r ≤ radius q d B)
    (hc : ∀ n, 0 ≤ c n) (h : Recursion c q d B r)
    {u : ℕ → X} {t w : ℝ} (hr0 : 0 < r) (ht : |t| ≤ r) (hw : 0 ≤ w)
    (hu : ∀ n, r ^ (n + 1) * ‖u n‖ ≤ w * c n) :
    Summable (fun n => ‖t ^ (n + 1) • u n‖) ∧
    ∀ N : ℕ, ‖(∑' n, t ^ (n + 1) • u n) - ∑ n ∈ range N, t ^ (n + 1) • u n‖ ≤
      (|t| / r) ^ (N + 1) * w * cap B := by
  obtain ⟨hs, hb⟩ := majorant hq hd hB hr hc h
  have hp (n N : ℕ) (hn : N ≤ n + 1) :
      ‖t ^ (n + 1) • u n‖ ≤ (|t| / r) ^ N * w * c n := by
    rw [mul_assoc]
    exact (RotationSeries.power_bound hr0 ht hn _).trans
      (mul_le_mul_of_nonneg_left (hu n) (by positivity))
  have hsum : Summable fun n => ‖t ^ (n + 1) • u n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hp n 0 (Nat.zero_le _)) (hs.mul_left _)
  refine ⟨hsum, fun N => ?_⟩
  apply le_of_tendsto (hsum.of_norm.hasSum.tendsto_sum_nat.sub_const
    (∑ n ∈ range N, t ^ (n + 1) • u n)).norm
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  rw [← sum_sdiff_eq_sub (range_mono hM)]
  refine (norm_sum_le _ _).trans ?_
  have hh := (hs.sum_le_tsum (range M \ range N) (fun n _ => hc n)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (|t| / r) ^ (N + 1) * w by positivity))
  rw [mul_sum]
  exact sum_le_sum fun n hn => hp n _ (by have := (mem_sdiff.mp hn).2; simp at this; omega)

theorem example_radius : (62 : ℝ) / 100000000 < radius (1 / 2) 1 4 := by
  norm_num [radius]

end RotationEnergyRadius
