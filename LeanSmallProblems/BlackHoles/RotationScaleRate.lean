module
public import LeanSmallProblems.BlackHoles.RotationLensTest

/-! # Stationarity, shell budgets and rates of divergence -/
@[expose] public section
noncomputable section
namespace RotationScaleRate

theorem gaussian {m n : ℝ} (h : m ^ 2 ≤ 2 * n) :
    2 * m - 2 * n ≤ 1 - (m - 1) ^ 2 := by
  linarith

theorem cap {u t v d d₀ : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (h : d + v ≤ d₀ + 2 * u) (hc : u ^ 2 ≤ t * v) :
    u ≤ 2 * t + d₀ / 2 := by
  by_contra! hn
  linarith only [hc, mul_le_mul_of_nonneg_left h ht.le, mul_nonneg ht.le hd,
    sq_nonneg (u - 2 * t), mul_lt_mul_of_pos_left hn ht]

theorem shell_sum {ι : Type*} [Fintype ι] (x y z : ι → ℝ)
    {δ b i : ℝ} (h : ∀ j, δ ≤ x j + y j + z j)
    (hx : ∑ j, x j ≤ b) (hy : ∑ j, y j ≤ 4 * i)
    (hz : ∑ j, z j ≤ 2 * i) :
    (Fintype.card ι : ℝ) * δ ≤ b + 6 * i := by
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_add_distrib] at h₁
  linarith only [h₁, hx, hy, hz]

theorem rate {t i f c b k δ : ℝ} (hk : 0 < k)
    (h : t * δ ≤ b + 6 * i) (h₁ : i ≤ c + k * f) :
    (t * δ - b - 6 * c) / (6 * k) ≤ f := by
  rw [div_le_iff₀ (by positivity : 0 < 6 * k)]
  linarith

theorem gap {δ c k : ℝ} (hδ : 0 < δ)
    {f : ℕ → ℝ} (h : ∀ n : ℕ, (n : ℝ) * δ ≤ c + k * f n)
    (hk : 0 < k) :
    ∃ n : ℕ, ∀ m ≥ n, (m : ℝ) * (δ / (2 * k)) < f m := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * c / δ)
  rw [div_lt_iff₀ hδ] at hn
  refine ⟨n, ?_⟩
  intro m hm
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * k)]
  have h₀ : (n : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [h m, hn, mul_le_mul_of_nonneg_right h₀ hδ.le]

end RotationScaleRate
