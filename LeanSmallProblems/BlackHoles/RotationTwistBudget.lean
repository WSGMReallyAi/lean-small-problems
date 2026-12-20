module
public import LeanSmallProblems.BlackHoles.RotationAxisBarrier

/-! # Absorbing negative cross coefficients in a finite family of paired squares -/
@[expose] public section
noncomputable section
namespace RotationTwistBudget

def d (g s : ℝ) := g * s ^ 2 / (1 + g * s ^ 2)
def gap (g s p z : ℝ) := g / (1 + g * s ^ 2) * (p + s * z) ^ 2

theorem range_d {g : ℝ} (hg : 1 ≤ g) (s : ℝ) :
    0 ≤ d g s ∧ d g s ≤ 1 := by
  have h : 0 < g := by linarith
  unfold d
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem reverse {g : ℝ} (hg : 1 ≤ g) (s p z : ℝ) :
    (1 - d g s) * p ^ 2 ≤ 2 * gap g s p z + 2 * d g s * z ^ 2 := by
  have h : 0 < g := by linarith
  have ht : 0 < 1 + g * s ^ 2 := by positivity
  unfold d gap
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg p),
    mul_nonneg h.le (sq_nonneg (p + 2 * s * z))]

theorem central {g : ℝ} (hg : 1 ≤ g) (hu : g ≤ 4) (s p z : ℝ) :
    (d g s) ^ 2 * z ^ 2 ≤ 2 * gap g s p z + 8 * d g s * p ^ 2 := by
  have h : 0 < g := by linarith
  have ht : 0 < 1 + g * s ^ 2 := by positivity
  have h1 : d g s * z ^ 2 ≤ 2 * gap g s p z + 8 * p ^ 2 := by
    unfold d gap
    field_simp
    linarith [mul_nonneg h.le (sq_nonneg (2 * p + s * z)),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg p),
      show 0 ≤ g * s ^ 2 * p ^ 2 by positivity]
  obtain ⟨hd,hd'⟩ := range_d hg s
  have ha : 0 ≤ gap g s p z := by unfold gap; positivity
  linarith [mul_le_mul_of_nonneg_left h1 hd, mul_le_mul_of_nonneg_right hd' ha]

theorem cross {g k : ℝ} (hg : 1 ≤ g) (hu : g ≤ 4) (hk : 1 ≤ k) (hv : k ≤ 4)
    (s p t q z : ℝ) :
    d g s * q ^ 2 ≤ 2 * gap g s p z + 4 * gap k t q z +
      8 * (d g s * p ^ 2) + 9 * (d k t * q ^ 2) := by
  obtain ⟨hd,hd'⟩ := range_d hg s
  have h0 : 0 < k := by linarith
  have ha : 0 ≤ gap k t q z := by unfold gap; positivity
  have hb := mul_nonneg (range_d hk t).1 (sq_nonneg q)
  linarith [mul_le_mul_of_nonneg_left (reverse hk t q z) hd,
    central hg hu s p z, central hk hv t q z,
    mul_le_mul_of_nonneg_right hd' ha, mul_le_mul_of_nonneg_right hd' hb,
    sq_nonneg ((d g s - d k t) * z)]

variable {ι : Type*} [Fintype ι]

theorem sum_cross (e : ι → ι → ℝ) (a b : ι → ℝ) (hs : ∀ i j, e i j = e j i) :
    (∑ i, ∑ j, 2 * e i j * (2 * a i + 4 * a j + 8 * b i + 9 * b j)) =
    ∑ i, (∑ j, e i j) * (12 * a i + 34 * b i) := by
  let f (i j : ι) := e i j * (8 * a i + 18 * b i)
  have h (i j : ι) : 2 * e i j * (2 * a i + 4 * a j + 8 * b i + 9 * b j) =
      e i j * (12 * a i + 34 * b i) - f i j + f j i := by
    unfold f
    rw [hs j i]
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := f)]
  ring

theorem reserve {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (hu : r ≤ 3)
    (h : e = 0 ∨ 40 * e < 3 - r) :
    0 < 1 - 12 * e ∧ 0 ≤ 3 - r - 34 * e ∧
      (3 - r - 34 * e = 0 → r = 3 ∧ e = 0) := by
  rcases h with h | h
  · subst e
    constructor
    · norm_num
    constructor
    · linarith
    intro hz
    exact ⟨by linarith,rfl⟩
  · refine ⟨by linarith, by linarith, ?_⟩
    intro hz
    exfalso
    linarith

end RotationTwistBudget
