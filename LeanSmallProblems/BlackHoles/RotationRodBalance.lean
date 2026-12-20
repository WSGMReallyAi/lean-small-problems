module
public import LeanSmallProblems.BlackHoles.RotationAxisPotential

/-! # Endpoint balance, axial stress and the area formula -/
@[expose] public section
noncomputable section
namespace RotationRodBalance
open Filter Topology Real

/-- For a dilation about the fixed endpoint, the two logarithmic
factors have directional derivatives 1 and 1 - h / D, before division by h. -/
theorem moving_factor {ρ z h d : ℝ} (hd : 0 < d) (hg : 0 < d - z)
    (hs : d ^ 2 = ρ ^ 2 + z ^ 2) :
    ((ρ ^ 2 + z * (z + h)) / d - (z + h)) / (d - z) = 1 - h / d := by
  field_simp
  linarith

theorem stress_density {h r D P T : ℝ} (hh : 0 < h) (hr : 0 < r) :
    (3 / h - 2 / h) * (D + P + T) - (2 / h - 1 / r) * (P + 2 * T) =
      (D - P - 3 * T) / h + (P + 2 * T) / r := by
  field_simp
  ring

/-- Removing the caps and the cutoff at infinity in the integrated identity. -/
theorem remove_cutoffs {h D P T I : ℝ} (hh : 0 < h)
    {d p t i cap tail err : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 D)) (hp : Tendsto p atTop (𝓝 P))
    (ht : Tendsto t atTop (𝓝 T)) (hi : Tendsto i atTop (𝓝 I))
    (hc : Tendsto cap atTop (𝓝 0)) (ha : Tendsto tail atTop (𝓝 0))
    (he : ∀ n, |err n| ≤ cap n + tail n)
    (stat : ∀ n, (d n - p n - 3 * t n) / h + i n + err n = 0) :
    h * I = P + 3 * T - D := by
  have hn : Tendsto err atTop (𝓝 0) := by
    have H : Tendsto (fun n => cap n + tail n) atTop (𝓝 0) := by simpa using hc.add ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using H.neg) H
      (fun n => (abs_le.mp (he n)).1) (fun n => (abs_le.mp (he n)).2)
  have H : (D - P - 3 * T) / h + I + 0 = 0 :=
    tendsto_nhds_unique (((((hd.sub hp).sub (ht.const_mul 3)).div_const h).add hi).add hn)
      (by simpa only [show (fun n => (d n - p n - 3 * t n) / h + i n + err n) =
        (fun _ : ℕ => 0) from funext stat] using
        (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds))
  field_simp at H
  linarith

/-- The Green kernel normalization uses three-volume divided by 2π. -/
theorem radial_green {x I : ℝ} {m near far : ℕ → ℝ}
    (hx : Tendsto m atTop (𝓝 x)) (hn : Tendsto near atTop (𝓝 0))
    (hf : Tendsto far atTop (𝓝 0)) (flux : ∀ n, m n = I - near n + far n) :
    x = I := by
  have h : m = fun n => I - near n + far n := funext flux
  rw [h] at hx
  simpa using tendsto_nhds_unique hx ((hn.const_sub I).add hf)

theorem poles {h D P T a b : ℝ} (hh : 0 < h)
    (ha : h * a = P + 3 * T - D) (hb : h * b = P + 3 * T - D) : a = b :=
  mul_left_cancel₀ hh.ne' (ha.trans hb.symm)

/-- Subtracting the singular logarithm converts the two Weyl equations
to the stress of the finite - energy local variable v. -/
theorem axial_stress {r : ℝ} (hr : 0 < r) (a b c d f : ℝ) :
    r * (((2 / r + a) ^ 2 - b ^ 2) / 4 + c - d) - (2 / r + a) + 1 / r =
      r * ((a ^ 2 - b ^ 2) / 4 + c - d) ∧
    2 * r * ((2 / r + a) * b / 4 + f) - b = 2 * r * (a * b / 4 + f) := by
  constructor <;> field_simp <;> ring

theorem vertical_variation (r a b c s t : ℝ) :
    r * ((a + c) * t - 2 * (b * s + c * t)) = r * (a - c) * t - 2 * r * b * s := by ring

theorem mass {h D P T L m M : ℝ}
    (balance : h * L = P + 3 * T - D) (energy : m = D + P + T)
    (adm : M - h / 2 = P / 2 + T) :
    4 * M = 2 * h + m + h * L := by linarith

theorem area {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L) :
    4 * π * h ^ 2 ≤ 4 * π * (h ^ 2 * exp L) ∧
    (exp (-L) / (2 * h)) * (4 * π * (h ^ 2 * exp L)) = 2 * π * h := by
  constructor
  · rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hL)
  · rw [Real.exp_neg]
    field_simp
    norm_num

theorem uniform_bound {h m L q j : ℝ} (hh : 0 < h) (hL : L ≤ 3 * m / h)
    (hm : m ≤ 2 * q / h + 4 * j ^ 2 / h ^ 3) : L ≤ 6 * q / h ^ 2 + 12 * j ^ 2 / h ^ 4 := by
  apply hL.trans
  calc
    _ ≤ 3 * (2 * q / h + 4 * j ^ 2 / h ^ 3) / h := by gcongr
    _ = _ := by field_simp; ring

end RotationRodBalance
