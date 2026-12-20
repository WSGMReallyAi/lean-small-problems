module
public import LeanSmallProblems.BlackHoles.RotationRowLimit
public import Mathlib.Tactic.FieldSimp

/-! # Transfer from a unit-scale existence theorem to prescribed finite data -/
@[expose] public section
noncomputable section
namespace RotationDilation
open RotationRowLimit

variable {I P : Type*} [Fintype I] [Finite P]

def matrix (G : I → I → ℝ) (Q : I → ℝ) : Option I → I → ℝ
  | none, j => Q j ^ 2
  | some i, j => G i j * Q j ^ 2

def shrink {J : Type*} (x : J → ℝ) (s : ℝ) (n : ℕ) : J → ℝ := fun i => x i / s ^ n

omit [Fintype I] in
theorem scaling (G : I → I → ℝ) (Q : I → ℝ) (s : ℝ) (n : ℕ) (i : Option I) (j : I) :
    matrix G (shrink Q s n) i j = matrix G Q i j / s ^ (2 * n) := by
  rw [mul_comm 2 n, pow_mul]
  cases i <;> simp only [matrix, shrink, div_pow, mul_div_assoc]

theorem scale_bound {s d ε : ℝ} {n : ℕ} (hs : 1 ≤ s) (hn : 0 < n) (he : 0 < ε)
    (hd : d < ε * s) : d / s ^ n < ε := by
  have hp : 0 < s := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have h := pow_le_pow_right₀ hs hn
  rw [pow_one] at h
  exact hd.trans_le (mul_le_mul_of_nonneg_left h he.le)

theorem small_rows {G : I → I → ℝ} {Q : I → ℝ} {s d ε : ℝ} {n : ℕ}
    (hk : Rows (matrix G Q) d) (hs : 1 ≤ s) (hn : 0 < n)
    (he : 0 < ε) (hd : d < ε * s) :
    Rows (matrix G (shrink Q s n)) ε := by
  have hp : 0 < s := by linarith
  intro i
  simp_rw [scaling, abs_div, abs_of_pos (by positivity : 0 < s ^ (2 * n)),
    div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact (scale_bound hs (by omega : 0 < 2 * n) he ((hk i).trans_lt hd)).le

theorem transfer {G : I → I → ℝ} {Q : I → ℝ} {J : P → ℝ}
    {d ε : ℝ} {n : ℕ} (hn : 0 < n) (he : 0 < ε)
    (hk : Rows (matrix G Q) d) (solveAt : ℝ → (I → ℝ) → (P → ℝ) → Prop)
    (unit : ∀ q j, Rows (matrix G q) ε → (∀ i, |j i| < ε) → solveAt 1 q j)
    (lift : ∀ s, 1 ≤ s → solveAt 1 (shrink Q s n) (shrink J s (n + 1)) → solveAt s Q J) :
    ∃ S : ℝ, ∀ s, S ≤ s → solveAt s Q J := by
  let _ := Fintype.ofFinite P
  refine ⟨max 1 (max d ‖J‖ / ε + 1), ?_⟩
  intro s hs
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hs
  have h : max d ‖J‖ < ε * s := by
    rw [mul_comm, ← div_lt_iff₀ he]
    linarith
  apply lift s h₁
  apply unit _ _ (small_rows hk h₁ hn he ((le_max_left _ _).trans_lt h))
  intro i
  have hp : 0 < s := by linarith
  rw [shrink, abs_div, abs_of_pos (by positivity : 0 < s ^ (n + 1))]
  have hi : |J i| ≤ ‖J‖ := by simpa using norm_le_pi_norm J i
  exact scale_bound h₁ (by omega) he (hi.trans_lt ((le_max_right _ _).trans_lt h))

end RotationDilation
