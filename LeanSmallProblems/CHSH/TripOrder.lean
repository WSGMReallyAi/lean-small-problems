module
public import LeanSmallProblems.CHSH.TripFive

/-! # Sharp quadratic order with a fixed list of five rotation choices -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
variable {I : Type*} [Fintype I] {μ : I → ℝ} {n : I → Vec} {p u v : ℝ}

theorem Choice.gain_sq (h : Choice p u v) (hp : 0 ≤ p) (hq : p ≤ 1) :
    gain p u v ^ 2 ≤ S u v := by
  have h1 : p * u ^ 2 ≤ u ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hq
  have h2 : (1 - p) * v ^ 2 ≤ v ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  unfold gain S
  linarith only [h1, h2, mul_nonneg h.left h.right,
    mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) (sq_nonneg (u - v))]

theorem spread_le {v : Vec} (h : ⟪v, v⟫ = 1) : |spread v| ≤ 1 := by
  rw [dot_vec] at h
  rw [spread, abs_le]
  constructor <;> linarith only [h, sq_nonneg (X v), sq_nonneg (Y v), sq_nonneg (Z v)]

theorem drift_le (L : Law μ n) : drift μ n ^ 2 ≤ 1 := by
  have e : |drift μ n| ≤ 1 := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [← L.total]
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (L.pos i)]
    exact mul_le_of_le_one_right (L.pos i) (spread_le (L.unit i))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) e 2).trans_eq (one_pow _)

theorem reach (L : Law μ n) (h : Choice p u v) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ w : Space, ⟪w, w⟫ = 1 ∧
    optimum p + gain p u v ^ 2 * drift μ n ^ 2 / (9 * S u v) ≤ mean μ n p w := by
  let k := gain p u v * drift μ n / 2
  refine ⟨psi u v k, psi_unit h.pos k, ?_⟩
  have hs := h.pos
  have a := L.perturbation h hp hq k
  have b : gain p u v ^ 2 * drift μ n ^ 2 ≤ S u v := le_trans
    (mul_le_of_le_one_right (sq_nonneg _) (drift_le L)) (h.gain_sq hp hq)
  have c : gain p u v ^ 2 * drift μ n ^ 2 / 2 ≤
      2 * (2 * S u v + k ^ 2) * (mean μ n p (psi u v k) - optimum p) := by
    convert a using 1
    dsimp only [k]
    ring
  have d : 2 * (2 * S u v + k ^ 2) ≤ 9 * S u v / 2 := by dsimp only [k]; linarith only [b]
  have e := nonneg_of_mul_nonneg_right (le_trans (by positivity) c)
    (by positivity : 0 < 2 * (2 * S u v + k ^ 2))
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [c, mul_le_mul_of_nonneg_right d e]

theorem lower (L : Law μ n) (h : Choice p u v) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ G : Game Space n,
      optimum p + gain p u v ^ 2 / (405 * S u v) * hSq μ n ≤ G.value μ p := by
  obtain ⟨e, hr, he⟩ := detector L
  obtain ⟨w, hw, hi⟩ := reach (L.move hr) h hp hq
  refine ⟨build L hr w hw, ?_⟩
  rw [build_value]
  apply le_trans _ hi
  apply add_le_add_right
  have s := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (gain p u v))]

/-- The lower constant depends only on the prior and is positive
away from the endpoints. The upper constant does not even depend on the prior. -/
theorem order (hp : 0 < p) (hq : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {J : Type*} [Fintype J] {ν : J → ℝ} {d : J → Vec},
      Law ν d → (∃ G : Game Space d, optimum p + c * hSq ν d ≤ G.value ν p) ∧
        ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (G : Game K d),
          G.value ν p ≤ optimum p + 3 * hSq ν d := by
  obtain ⟨u, v, h⟩ := choose hp.le hq.le
  have hg := h.gain_pos hp hq
  have hs := h.pos
  exact ⟨_, show 0 < gain p u v ^ 2 / (405 * S u v) by positivity,
    fun L => ⟨lower L h hp.le hq.le, fun G => G.stability L hp.le hq.le⟩⟩

end CHSH.Trip.W
