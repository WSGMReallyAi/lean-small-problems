module
public import LeanSmallProblems.BlackHoles.RotationFloorPressureWord

/-! # Parameter dependence of pressure for actual binary words -/
@[expose] public section
noncomputable section
namespace RotationFloorChargePressure
open Real Filter Topology Finset RotationFloorPressureWord

variable {H G : ∀ n, Word n → ℝ} {D p P Q : ℝ}

theorem levelGain (h : ∀ n w, 0 < H n w)
    (gain : ∀ (n : ℕ) w, exp (n * D) * H n w ≤ G n w)
    (hp : 0 ≤ p) (n : ℕ) :
    exp (n * D * p) * Z H p n ≤ Z G p n := by
  unfold Z
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [Real.exp_mul, ← mul_rpow (exp_pos _).le (h n w).le]
  exact rpow_le_rpow (mul_nonneg (exp_pos _).le (h n w).le) (gain n w) hp

theorem pressureGain (h : ∀ n w, 0 < H n w)
    (gain : ∀ (n : ℕ) w, exp (n * D) * H n w ≤ G n w)
    (hp : 0 ≤ p)
    (lim₁ : Tendsto (fun n => log (Z H p n) / (n : ℝ)) atTop (𝓝 P))
    (lim₂ : Tendsto (fun n => log (Z G p n) / (n : ℝ)) atTop (𝓝 Q)) :
    D * p + P ≤ Q := by
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add lim₁) lim₂
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have l := log_le_log (mul_pos (exp_pos _) (positive h p n)) (levelGain h gain hp n)
  rw [log_mul (exp_pos _).ne' (positive h p n).ne', log_exp] at l
  field_simp
  linarith

theorem criticalShift {x y m M u v D : ℝ} (hx : 0 < x) (hD : 0 < D)
    (hm : 0 < m) (hM : 0 < M) (uv : D * x ≤ u) (root : v = 0)
    (anti : y ≤ x → u ≤ v)
    (rate : x ≤ y → u - v ≤ M * (y - x) ∧ m * (y - x) ≤ u - v) :
    x < y ∧ D * x / M ≤ y - x ∧ y - x ≤ u / m := by
  have pos := mul_pos hD hx
  have xy : x < y := lt_of_not_ge fun h => by linarith [anti h]
  obtain ⟨a,b⟩ := rate xy.le
  exact ⟨xy, (div_le_iff₀ hM).mpr (by linarith), (le_div_iff₀ hm).mpr (by linarith)⟩

theorem killedLevel (g : ∀ n w, 0 < G n w) (h : ∀ n w, 0 < H n w)
    (bound : ∀ n w, G n w ≤ exp (-(n * D)) * H n w)
    (hp : 0 ≤ p) {K : ℝ} (pk : 0 < K) (q : Quasi H K)
    (zero : Tendsto (fun n => log (Z H p n) / (n : ℝ)) atTop (𝓝 0)) (n : ℕ) :
    Z G p n ≤ exp (-(n * D * p)) * K ^ p := by
  obtain ⟨_, top⟩ := atZero h pk q hp zero n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left top (exp_pos _).le)
  unfold Z
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  have a := rpow_le_rpow (g n w).le (bound n w) hp
  rw [mul_rpow (exp_pos _).le (h n w).le, ← Real.exp_mul, neg_mul] at a
  exact a

theorem dampedSum {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∑ k ∈ range n, exp (-(k * x))) ≤ 1 + 1/x := by
  have e := Real.add_one_le_exp x
  have diff : (1 + 1/x) * (exp x - 1) ≥ exp x := by
    field_simp
    linarith
  have shift : ∀ k : ℕ, exp (-((↑k + 1) * x)) * exp x = exp (-(k * x)) := by
    intro k
    rw [← exp_add]
    congr 1
    ring
  suffices (∑ k ∈ range n, exp (-(k * x))) +
      (1 + 1/x) * exp (-(n * x)) ≤ 1 + 1/x by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have b := mul_le_mul_of_nonneg_right diff (exp_pos (-((↑n + 1) * x))).le
    rw [mul_comm (exp x), shift n] at b
    have k := congrArg (fun z => (1 + 1/x) * z) (shift n)
    linarith

end RotationFloorChargePressure
