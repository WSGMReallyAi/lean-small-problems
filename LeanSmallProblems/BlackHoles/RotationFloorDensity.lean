module
public import LeanSmallProblems.BlackHoles.RotationFloorPacking

/-! # From the weighted square-root bound to all powers
The entropy test is an exponential moment of the scalar coordinates
alone. The converse on the exponential weight uses an explicit lower
bound on gaps, not a claim that all truncation candidates are missing.
-/
@[expose] public section
noncomputable section
namespace RotationFloorDensity
open Real Filter RotationFloorPacking

theorem interpolate {g e p s : ℝ} (pg : 0 < g) (pp : 0 < p) (up : 2 * p < 1) :
    g ^ p ≤ exp (s * e / 2) * √g + exp (-(s * p / (1 - 2 * p)) * e) := by
  let a := exp (s * e / 2) * √g
  let b := exp (-(s * p / (1 - 2 * p)) * e)
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have eq : g ^ p = a ^ (2 * p) * b ^ (1 - 2 * p) := by
    unfold a b
    rw [mul_rpow (exp_pos _).le (sqrt_nonneg _), sqrt_eq_rpow,
      ← rpow_mul pg.le, show 1 / 2 * (2 * p) = p by ring, ← exp_mul, ← exp_mul,
      mul_right_comm, ← exp_add, show s * e / 2 * (2 * p) +
        -(s * p / (1 - 2 * p)) * e * (1 - 2 * p) = 0 by
          have ne := (sub_pos.mpr up).ne'
          field_simp
          ring, exp_zero, one_mul]
  calc
    _ = _ := eq
    _ ≤ (a + b) ^ (2 * p) * (a + b) ^ (1 - 2 * p) := by
      exact mul_le_mul (rpow_le_rpow pa.le (le_add_of_nonneg_right pb.le) (by positivity))
        (rpow_le_rpow pb.le (le_add_of_nonneg_left pa.le) (by linarith))
        (by positivity) (by positivity)
    _ = a + b := by rw [← rpow_add (by positivity), add_sub_cancel, rpow_one]

theorem test {H e m : ℕ → ℝ}
    (pos : ∀ i, 0 < H i) (decr : StrictAnti H) (mass : StrictAnti m)
    (cuts : ∀ i j, i < j → Nonempty (Cut (H i) (H j) (e i) (m i - m j)))
    {s p : ℝ} (ps : 0 ≤ s) (us : s < 1) (pp : 0 < p) (up : 2 * p < 1)
    (density : Summable (fun i => exp (-(s * p / (1 - 2 * p)) * e i))) :
    Summable (fun i => (m i - m (i + 1)) ^ p) := by
  have b := groups pos decr mass.antitone cuts strictMono_id ps us
  exact (b.add density).of_nonneg_of_le
    (fun i => rpow_nonneg (sub_nonneg.mpr (mass (Nat.lt_succ_self i)).le) p)
    (fun i => interpolate (sub_pos.mpr (mass (Nat.lt_succ_self i))) pp up)

theorem allPowers {H e m : ℕ → ℝ}
    (pos : ∀ i, 0 < H i) (decr : StrictAnti H) (mass : StrictAnti m)
    (cuts : ∀ i j, i < j → Nonempty (Cut (H i) (H j) (e i) (m i - m j)))
    (sparse : ∀ r : ℝ, 0 < r → Summable (fun i => exp (-r * e i)))
    {p : ℝ} (pp : 0 < p) : Summable (fun i => (m i - m (i + 1)) ^ p) := by
  rcases lt_or_ge (2 * p) 1 with up | up
  · exact test pos decr mass cuts (s := 1 / 2) (by norm_num) (by norm_num) pp up
      (sparse _ (div_pos (by positivity) (by linarith)))
  have b := groups pos decr mass.antitone cuts strictMono_id
    (s := 0) le_rfl (by norm_num)
  simp only [id_eq, zero_mul, zero_div, exp_zero, one_mul, sqrt_eq_rpow] at b
  have zero := b.tendsto_atTop_zero
  have ev := zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨n, hn⟩ := eventually_atTop.1 ev
  apply (summable_nat_add_iff n).mp
  refine ((summable_nat_add_iff n).mpr b).of_nonneg_of_le ?_ ?_
  · exact fun i => rpow_nonneg (sub_nonneg.mpr (mass (Nat.lt_succ_self _)).le) p
  intro i
  have a := hn (i + n) (by omega)
  have l := sub_pos.mpr (mass (Nat.lt_succ_self (i + n)))
  apply rpow_le_rpow_of_exponent_ge l _ (by linarith)
  by_contra! hi
  exact (not_lt.mpr (one_le_rpow hi.le (by norm_num : (0 : ℝ) ≤ 1 / 2))) a

theorem obstruction {g e : ℕ → ℝ} {b : ℝ}
    (lower : ∀ᶠ i in atTop, exp (-(2 * b) * e i) ≤ g i) :
    ¬ Summable (fun i => exp (b * e i) * √(g i)) := by
  intro h
  have small := h.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨i, hi, low⟩ := (small.and lower).exists
  have v := mul_le_mul_of_nonneg_left (sqrt_le_sqrt low) (exp_pos (b * e i)).le
  rw [← exp_half, ← exp_add, show b * e i + -(2 * b) * e i / 2 = 0 by ring, exp_zero] at v
  exact hi.not_ge v

end RotationFloorDensity
