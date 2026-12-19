module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Basic.Real.Basic

/-! # Passing a finite positive certificate to an infinite quadratic form
See notes/rotation-parity.md. The comparison form can have finitely many
negative directions. No Galerkin completeness assumption is made. -/
@[expose] public section
noncomputable section
namespace RotationCompression

variable {X K : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

abbrev Form (X : Type*) [AddCommGroup X] [Module ℝ X] := X →ₗ[ℝ] X →ₗ[ℝ] ℝ

/-- W consists of test fields, R of the corresponding signed inverse images.
a is the auxiliary coordinate for the optional charge penalty. -/
structure Test (H D : Form X) (L : X →ₗ[ℝ] ℝ) (N : X →ₗ[ℝ] K) where
  W : K →ₗ[ℝ] X
  R : K →ₗ[ℝ] X
  a : K →ₗ[ℝ] ℝ
  symH : ∀ x y, H x y = H y x
  symD : ∀ x y, D x y = D y x
  bound : ∀ x, D x x ≤ H x x
  good : ∀ x, N x = 0 → x ≠ 0 → 0 < D x x
  image : ∀ k x, D (R k) x = H (W k) x + a k * L x
  check : ∀ k, k ≠ 0 →
    0 < H (W k) (W k) + 2 * a k * L (W k) - D (R k) (R k) - (a k) ^ 2 / 1000

variable {H D : Form X} {L : X →ₗ[ℝ] ℝ} {N : X →ₗ[ℝ] K}

omit [FiniteDimensional ℝ K] in
theorem shift (T : Test H D L N) (x : X) (k : K) :
    D (x - T.W k + T.R k) (x - T.W k + T.R k) +
      (H (T.W k) (T.W k) + 2 * T.a k * L (T.W k) - D (T.R k) (T.R k) - (T.a k) ^ 2 / 1000) ≤
    H x x + 1000 * (L x)^2 := by
  have hb := T.bound (x - T.W k)
  have hi := T.image k x
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hb ⊢
  linarith only [hb, hi, T.image k (T.W k), T.symH x (T.W k), T.symD x (T.R k),
    T.symD (T.W k) (T.R k), sq_nonneg (1000*L x - T.a k)]

theorem match_negative (T : Test H D L N) :
    Function.Surjective (N.comp (T.W - T.R)) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [injective_iff_map_eq_zero]
  intro k hk
  by_contra hn
  have he : N (0 - T.W k + T.R k) = 0 := by
    rw [zero_sub, neg_add_eq_sub, ← neg_sub, map_neg]
    change N (T.W k - T.R k) = 0 at hk
    rw [hk, neg_zero]
  have hd : 0 ≤ D (0 - T.W k + T.R k) (0 - T.W k + T.R k) := by
    by_cases h : 0 - T.W k + T.R k = 0
    · rw [h]; simp
    exact (T.good _ he h).le
  have hs := shift T 0 k
  rw [map_zero H, LinearMap.zero_apply, map_zero L] at hs
  linarith [T.check k hn]

theorem positive (T : Test H D L N) {x : X} (hx : x ≠ 0) :
    0 < H x x + 1000 * (L x)^2 := by
  obtain ⟨k, hk⟩ := match_negative T (N x)
  change N (T.W k - T.R k) = N x at hk
  by_cases h : k = 0
  · subst k
    simp only [map_zero, sub_zero] at hk
    linarith [T.good x hk.symm hx, T.bound x, sq_nonneg (L x)]
  have he : N (x - T.W k + T.R k) = 0 := by
    rw [map_sub] at hk
    rw [map_add, map_sub, ← hk]
    abel
  have hd : 0 ≤ D (x - T.W k + T.R k) (x - T.W k + T.R k) := by
    by_cases h' : x - T.W k + T.R k = 0
    · rw [h']; simp
    exact (T.good _ he h').le
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos hd (T.check k h)) (shift T x k)

theorem transfer {q m f : ℝ} (hm : 0 ≤ m) (hf : f ^ 2 ≤ m / 10 ^ 10)
    (hp : 0 < q - m / 10 ^ 6 + 1000 * f ^ 2) : 0 < q := by linarith

end RotationCompression
