module
public import LeanSmallProblems.CHSH.TripAnisotropy

/-! # Weighted scalar and vector operations for a common question law -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : I → ℝ} {n : I → Vec}

def E (μ : I → ℝ) (f : I → ℝ) := ∑ i, μ i * f i
def EV (μ : I → ℝ) (f : I → H) := ∑ i, μ i • f i
def EE (μ : I → ℝ) (T : I → I → ℝ) := E μ fun i => E μ (T i)

theorem E_add (f g : I → ℝ) :
    E μ (fun i => f i + g i) = E μ f + E μ g := by simp [E, mul_add, sum_add_distrib]

theorem E_sub (f g : I → ℝ) :
    E μ (fun i => f i - g i) = E μ f - E μ g := by simp [E, mul_sub, sum_sub_distrib]

theorem E_neg (f : I → ℝ) :
    E μ (fun i => -f i) = -E μ f := by simp [E]

theorem E_l (a : ℝ) (f : I → ℝ) :
    E μ (fun i => a * f i) = a * E μ f := by
  simp only [E, mul_sum, mul_left_comm a]

theorem E_r (f : I → ℝ) (a : ℝ) :
    E μ (fun i => f i * a) = E μ f * a := by simp [E, sum_mul, mul_assoc]

theorem E_div (f : I → ℝ) (a : ℝ) :
    E μ (fun i => f i / a) = E μ f / a := by simp only [div_eq_mul_inv, E_r]

theorem E_const (L : Law μ n) (a : ℝ) : E μ (fun _ => a) = a := by
  rw [E, ← sum_mul, L.total, one_mul]

theorem E_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : E μ f = E μ g :=
  congrArg (E μ) (funext h)

theorem E_support (L : Law μ n) {f g : I → ℝ} (h : ∀ i, 0 < μ i → f i = g i) :
    E μ f = E μ g := by
  apply sum_congr rfl
  intro i _
  rcases (L.pos i).eq_or_lt with e|e
  · rw [← e, zero_mul, zero_mul]
  · rw [h i e]

theorem E_mono (L : Law μ n) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : E μ f ≤ E μ g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (L.pos i)

theorem E_nn (L : Law μ n) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ E μ f :=
  sum_nonneg fun i _ => mul_nonneg (L.pos i) (h i)

theorem E_eq_zero (L : Law μ n) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (z : E μ f = 0)
    {i : I} (hi : 0 < μ i) : f i = 0 := by
  have he := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (L.pos j) (h j))).mp z i (mem_univ i)
  exact (mul_eq_zero.mp he).resolve_left hi.ne'

theorem E_swap (T : I → I → ℝ) :
    E μ (fun i => E μ fun j => T i j) = E μ (fun j => E μ fun i => T i j) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem EE_mono (L : Law μ n) {f g : I → I → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    EE μ f ≤ EE μ g := E_mono L fun i => E_mono L (h i)

theorem EV_left (f : I → H) (x : H) :
    ⟪EV μ f, x⟫ = E μ (fun i => ⟪f i, x⟫) := by
  simp only [EV, E, sum_inner, real_inner_smul_left]

theorem EV_right (f : I → H) (x : H) :
    ⟪x, EV μ f⟫ = E μ (fun i => ⟪x, f i⟫) := by
  simp only [EV, E, inner_sum, real_inner_smul_right]

theorem EV_bound (L : Law μ n) {f : I → H} {a : ℝ} (h : ∀ i, ‖f i‖ ≤ a) :
    ‖EV μ f‖ ≤ a := by
  exact (norm_sum_le _ _).trans ((sum_le_sum (g := fun i => μ i * a) (by
    intro i _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (L.pos i)]
    exact mul_le_mul_of_nonneg_left (h i) (L.pos i))).trans_eq (E_const L a))

end CHSH.Trip.W
