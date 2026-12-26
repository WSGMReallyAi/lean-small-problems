module
public import LeanSmallProblems.CHSH.SharedSignPVM

/-! # A contractive approximation to the sign of a difference of projections -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- F and G are half the sum and half the difference of two reflections. -/
structure Motion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : H →ₗ[ℝ] H
  g : H →ₗ[ℝ] H
  adjF : ∀ x y, ⟪f x, y⟫ = ⟪x, f y⟫
  adjG : ∀ x y, ⟪g x, y⟫ = ⟪x, g y⟫
  anti : ∀ x, g (f x) = -f (g x)
  energy : ∀ x y, ⟪f x, f y⟫ + ⟪g x, g y⟫ = ⟪x, y⟫

namespace Motion
variable (A : Motion H)
def pos : H →ₗ[ℝ] H := LinearMap.id + A.f
def neg : H →ₗ[ℝ] H := LinearMap.id - A.f

theorem pos_apply (x : H) : A.pos x = x + A.f x := rfl
theorem neg_apply (x : H) : A.neg x = x - A.f x := rfl

theorem pos_adj (x y : H) : ⟪A.pos x, y⟫ = ⟪x, A.pos y⟫ := by
  rw [pos_apply, pos_apply, inner_add_left, inner_add_right, A.adjF]

theorem neg_adj (x y : H) : ⟪A.neg x, y⟫ = ⟪x, A.neg y⟫ := by
  rw [neg_apply, neg_apply, inner_sub_left, inner_sub_right, A.adjF]

theorem pos_f (x : H) : A.pos (A.f x) = A.f (A.pos x) := by
  rw [pos_apply, pos_apply, map_add]

theorem neg_f (x : H) : A.neg (A.f x) = A.f (A.neg x) := by
  rw [neg_apply, neg_apply, map_sub]

theorem total (x y : H) :
    ⟪A.pos x, A.pos y⟫ + ⟪A.neg x, A.neg y⟫ + 2 * ⟪A.g x, A.g y⟫ = 4 * ⟪x, y⟫ := by
  simp only [pos_apply, neg_apply, inner_add_left, inner_sub_left, inner_sub_right,
    inner_add_right]
  linarith only [A.energy x y]

theorem total_sq (x : H) :
    ‖A.pos x‖ ^ 2 + ‖A.neg x‖ ^ 2 + 2 * ‖A.g x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using A.total x x

theorem bias (x y : H) :
    ⟪A.pos x, A.pos y⟫ - ⟪A.neg x, A.neg y⟫ = 4 * ⟪x, A.f y⟫ := by
  simp only [pos_apply, neg_apply, inner_add_left, inner_sub_left, inner_sub_right,
    inner_add_right]
  linarith only [A.adjF x y]

def Respects (T : H →ₗ[ℝ] H) : Prop :=
  (∀ x, T (A.f x) = A.f (T x)) ∧ (∀ x, T (A.g x) = A.g (T x))

theorem Respects.plus {A : Motion H} {T : H →ₗ[ℝ] H} (h : A.Respects T) (x : H) :
    T (A.pos x) = A.pos (T x) := by rw [pos_apply, pos_apply, map_add, h.1]

theorem Respects.minus {A : Motion H} {T : H →ₗ[ℝ] H} (h : A.Respects T) (x : H) :
    T (A.neg x) = A.neg (T x) := by rw [neg_apply, neg_apply, map_sub, h.1]

theorem Respects.flip {A : Motion H} {T : H →ₗ[ℝ] H} (h : A.Respects T) :
    A.Respects (-T) := by
  constructor <;> intro x <;> simp [h.1, h.2]

/-- The two straight steps add or subtract one. The third step
reverses the signs of the score and of the accumulated offset. -/
def walk : ℕ → ℝ → (H →ₗ[ℝ] H)
  | 0, r => if 0 ≤ r then LinearMap.id else -LinearMap.id
  | n + 1, r =>
    (1 / 4 : ℝ) • ((A.pos.comp (walk n (r + 1))).comp A.pos +
      (A.neg.comp (walk n (r - 1))).comp A.neg -
      (2:ℝ) • ((A.g.comp (walk n (-r))).comp A.g))

theorem walk_succ (n : ℕ) (r : ℝ) (x : H) :
    A.walk (n + 1) r x = (1 / 4 : ℝ) •
      (A.pos (A.walk n (r + 1) (A.pos x)) + A.neg (A.walk n (r - 1) (A.neg x)) -
        (2:ℝ) • A.g (A.walk n (-r) (A.g x))) := by
  rw [walk]; rfl

theorem kernel (n : ℕ) (r : ℝ) (x y : H) :
    4 * ⟪A.walk (n + 1) r x, y⟫ =
      ⟪A.walk n (r + 1) (A.pos x),A.pos y⟫ + ⟪A.walk n (r - 1) (A.neg x),A.neg y⟫ -
        2 * ⟪A.walk n (-r) (A.g x),A.g y⟫ := by
  rw [walk_succ, real_inner_smul_left, inner_sub_left, inner_add_left, real_inner_smul_left,
    pos_adj, neg_adj, A.adjG]
  ring

theorem walk_comm {T : H →ₗ[ℝ] H} (h : A.Respects T) (n : ℕ) (r : ℝ) (x : H) :
    T (A.walk n r x) = A.walk n r (T x) := by
  induction n generalizing r x with
  | zero => rw [walk]; split <;> simp
  | succ n ih =>
    simp only [walk_succ, map_smul, map_sub, map_add, h.plus, h.minus, h.2, ih]

theorem walk_adj (n : ℕ) (r : ℝ) (x y : H) :
    ⟪A.walk n r x, y⟫ = ⟪x, A.walk n r y⟫ := by
  suffices h : ∀ r x y, ⟪A.walk n r x, y⟫ = ⟪A.walk n r y, x⟫ by
    rw [h r x y, real_inner_comm]
  clear r x y
  induction n with
  | zero =>
    intro r x y
    rw [walk]
    split <;> simp [real_inner_comm x y]
  | succ n ih =>
    intro r x y
    have h := A.kernel n r x y
    rw [ih (r + 1) (A.pos x) _, ih (r - 1) (A.neg x) _, ih (-r) (A.g x) _] at h
    linarith only [h, A.kernel n r y x]

theorem walk_energy (n : ℕ) (r : ℝ) (x y : H) :
    2 * ⟪A.walk n r x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  induction n generalizing r x y with
  | zero =>
    rw [walk]
    split
    · simp only [LinearMap.id_apply]
      have h := sq_nonneg ‖x - y‖
      rw [norm_sub_sq_real] at h
      linarith
    · simp only [LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left]
      have h := sq_nonneg ‖x + y‖
      rw [norm_add_sq_real] at h
      linarith
  | succ n ih =>
    have h := ih (-r) (A.g x) (-A.g y)
    rw [inner_neg_right, norm_neg] at h
    linarith only [ih (r + 1) (A.pos x) (A.pos y), ih (r - 1) (A.neg x) (A.neg y),
      h, A.total_sq x, A.total_sq y, A.kernel n r x y]

theorem walk_bound (n : ℕ) (r : ℝ) (x : H) : ‖A.walk n r x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := A.walk_energy n r x (A.walk n r x)
  rw [real_inner_self_eq_norm_sq] at h
  linarith
end Motion

end CHSH.Quantum.Shared.SignQuantum
