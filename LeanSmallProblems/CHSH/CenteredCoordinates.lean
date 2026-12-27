module
public import LeanSmallProblems.CHSH.CenteredSpectral
public import LeanSmallProblems.CHSH.CenteredSquare

/-! # Computing the three scalar resources directly on letter vectors -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open scoped RealInnerProductSpace
open Axis

/-- A direction in a two-projection block with lower coordinate norm squared w.
s is the ratio between the lower components of the plus projection and the vector. -/
def ray (c s w : ℝ) : Point :=
  point ((s ^ 2 / (1 - c) + (1 - s) ^ 2 / c) * w)
        (s / (1 - c) * w)
        ((s ^ 2 / (1 - c) - s) / c * w)

theorem ray_smul (c s w : ℝ) : ray c s w = w • ray c s 1 := by
  funext i; cases i <;> simp only [ray, point, Pi.smul_apply, smul_eq_mul] <;> ring

theorem ray_sum {I : Type*} (T : Finset I) (c s : ℝ) (w : I → ℝ) :
    ∑ i ∈ T, ray c s (w i) = ray c s (∑ i ∈ T, w i) := by
  simp_rw [ray_smul c s (w _), ← sum_smul]
  exact (ray_smul c s _).symm

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def coords (c : ℝ) (a b : H) : Point :=
  point (‖b‖ ^ 2 / (1 - c) + ‖a - b‖ ^ 2 / c)
        (⟪a, b⟫ / (1 - c))
        ((‖b‖ ^ 2 / (1 - c) - ⟪a, b⟫) / c)

theorem coords_smul (c s : ℝ) (a : H) :
    coords c a (s • a) = ray c s (‖a‖ ^ 2) := by
  have ht : a - s • a = (1 - s) • a := by rw [sub_smul, one_smul]
  funext i
  cases i <;> simp only [coords, ray, point, ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_self_eq_norm_sq] <;> ring

theorem coords_zero (c : ℝ) : coords c (0 : H) 0 = 0 := by
  funext i; cases i <;> simp [coords, point]

theorem neutral_coords {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (a b : H)
    (h : b = 0 ∨ b = a ∨ a = 0 ∨ b = (1 - c) • a) :
    Square (coords c a b) := by
  have hp : 0 < 1 - c := sub_pos.mpr h1
  rcases h with hn | hq | hf | hg
  · subst b
    constructor <;> simp only [coords, point, norm_zero, inner_zero_right, sub_zero, zero_div,
      zero_pow, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, zero_add] <;>
      first | exact le_rfl | positivity
  · subst b
    have he : Square (point (‖a‖ ^ 2 / (1 - c)) (‖a‖ ^ 2 / (1 - c))
        (‖a‖ ^ 2 / (1 - c))) := ⟨by change 0 ≤ ‖a‖ ^ 2 / (1 - c); positivity,
        by change 0 ≤ ‖a‖ ^ 2 / (1 - c); positivity, le_rfl, le_rfl⟩
    convert he using 1
    funext i
    cases i <;> simp [coords, point]
    field_simp
    ring
  · subst a
    let w := ‖b‖ ^ 2 / (1 - c) / c
    have hw : 0 ≤ w := by unfold w; positivity
    have he : Square (point w 0 w) := ⟨le_rfl, hw, hw, le_rfl⟩
    convert he using 1
    funext i
    cases i <;> simp [coords, point, w]
    field_simp
    ring
  · subst b
    rw [coords_smul]
    have he : Square (point (‖a‖ ^ 2) (‖a‖ ^ 2) 0) :=
      ⟨sq_nonneg _, le_rfl, le_rfl, sq_nonneg _⟩
    convert he using 1
    funext i
    cases i <;> simp only [ray, point] <;> field_simp <;> ring

theorem coords_sum {I : Type*} [Fintype I] (T : I → H →ₗ[ℝ] H)
    (ht : ∀ v w, ∑ i, ⟪T i v, T i w⟫ = ⟪v, w⟫) (c : ℝ) (a b : H) :
    ∑ i, coords c (T i a) (T i b) = coords c a b := by
  have hn (x : H) : ∑ i, ‖T i x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using ht x x
  funext i
  cases i <;> simp only [Finset.sum_apply, coords, point, ← map_sub, sum_add_distrib,
    sum_sub_distrib, ← sum_div, hn, ht]

end CHSH.Centered
