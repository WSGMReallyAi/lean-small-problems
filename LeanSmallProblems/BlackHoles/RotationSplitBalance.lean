module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Electric and magnetic moments of a rotating constant-scalar background -/
@[expose] public section
noncomputable section
namespace RotationSplitBalance

variable {ι : Type*} [Fintype ι]

def moment (a u : ι → ℝ) := ∑ i, a i * u i
def re (q p : ι → ℝ) (i : ι) := q i ^ 2 - p i ^ 2
def im (q p : ι → ℝ) (i : ι) := 2 * q i * p i

theorem source (a q p : ι → ℝ) (x y : ℝ) :
    (∑ i, a i * (re q p i * x + im q p i * y)) =
    moment a (re q p) * x + moment a (im q p) * y := by
  unfold moment
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem two_points {u v x y z w : ℝ} (h : x * w ≠ y * z)
    (h₁ : u * x + v * y = 0) (h₂ : u * z + v * w = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show u * (x*w - y*z) = 0 by
      linear_combination w * h₁ - y * h₂)).resolve_right (sub_ne_zero.mpr h)
  · apply (mul_eq_zero.mp (show v * (x*w - y*z) = 0 by
      linear_combination x * h₂ - z * h₁)).resolve_right (sub_ne_zero.mpr h)

theorem modulus (q p : ℝ) :
    (q ^ 2 - p ^ 2) ^ 2 + (2 * q * p) ^ 2 = (q ^ 2 + p ^ 2) ^ 2 := by ring

theorem square_root {x y w : ℝ} (hw : 0 ≤ w) (h : x ^ 2 + y ^ 2 = w ^ 2) :
    ∃ q p : ℝ, q ^ 2 - p ^ 2 = x ∧ 2 * q * p = y ∧ q ^ 2 + p ^ 2 = w := by
  have ha : 0 ≤ (w+x)/2 := by nlinarith [sq_nonneg y]
  rcases ha.eq_or_lt with e|e
  · have hx : x = -w := by linarith
    have hy : y = 0 := by nlinarith
    exact ⟨0, √w, by simp [Real.sq_sqrt hw, hx], by simp [hy], by simp [Real.sq_sqrt hw]⟩
  let q := √((w+x)/2)
  have hq : 0 < q := Real.sqrt_pos.mpr e
  have hq2 : q ^ 2 = (w+x)/2 := Real.sq_sqrt ha
  let p := y/(2*q)
  have hp : 2*q*p = y := by unfold p; field_simp
  have hp2 : p ^ 2 = (w-x)/2 := by
    apply mul_left_cancel₀ (show (4*q^2) ≠ 0 by positivity)
    calc
      4*q^2*p^2 = (2*q*p)^2 := by ring
      _ = 4*q^2*((w-x)/2) := by rw [hp, hq2]; nlinarith
  exact ⟨q,p,by linarith,hp,by linarith⟩

/-- Arbitrary finite field labels and any family of scalar equations.
The prescribed weights are the squared magnitudes of each charge pair. -/
theorem realize {J : Type*} (a : J → ι → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∃ q p : ι → ℝ, (∀ i, q i ^ 2 + p i ^ 2 = w i) ∧
      ∀ j, moment (a j) (re q p) = 0 ∧ moment (a j) (im q p) = 0) ↔
    (∃ x y : ι → ℝ, (∀ i, x i ^ 2 + y i ^ 2 = w i ^ 2) ∧
      ∀ j, moment (a j) x = 0 ∧ moment (a j) y = 0) := by
  constructor
  · rintro ⟨q,p,hwq,h⟩
    exact ⟨re q p, im q p, fun i => (modulus _ _).trans (by rw [hwq]), h⟩
  · rintro ⟨x,y,he,h⟩
    choose q p hq using fun i => square_root (hw i) (he i)
    have hx : re q p = x := funext fun i => (hq i).1
    have hy : im q p = y := funext fun i => (hq i).2.1
    exact ⟨q,p,fun i => (hq i).2.2,by rw [hx, hy]; exact h⟩

theorem gram (a x y : ι → ℝ) :
    (∑ i, ∑ j, a i * a j * (x i * x j + y i * y j)) =
    moment a x ^ 2 + moment a y ^ 2 := by
  unfold moment
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem no_kernel {J : Type*} (a : J → ι → ℝ)
    (h : ∀ u : ι → ℝ, (∀ j, moment (a j) u = 0) → ∀ i, u i = 0)
    {q p : ι → ℝ} (hx : ∀ j, moment (a j) (re q p) = 0)
    (hy : ∀ j, moment (a j) (im q p) = 0)
    (i : ι) : q i = 0 ∧ p i = 0 := by
  have he : (re q p i) ^ 2 + (im q p i) ^ 2 = (q i ^ 2 + p i ^ 2) ^ 2 := modulus _ _
  rw [h _ hx i, h _ hy i] at he
  have hz : q i ^ 2 + p i ^ 2 = 0 := by nlinarith
  constructor <;> nlinarith [sq_nonneg (q i), sq_nonneg (p i)]

end RotationSplitBalance
