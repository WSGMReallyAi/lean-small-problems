module
public import LeanSmallProblems.CHSH.SharedEdges

/-! # Estimates for an alternating path and two-answer couplings -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.PathBound

/-- The two successive conditional energy tests use the same middle term. -/
theorem pair {r u v m e a b c : ℝ}
    (left : 2 * r * u ≤ (1 + e) * m + b - a)
    (right : 2 * r * v ≤ (1 + e) * m + c - b) :
    2 * (r * (u + v) - (1 + e) * m) ≤ c - a := by
  linarith

theorem telescope (a : ℕ → ℝ) {L m : ℝ} (start : a 0 = 0)
    (step : ∀ j, L ≤ a (j + 1) - a j) (cap : ∀ j, a j ≤ m) : L ≤ 0 := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (m / L)
  have lt := (div_lt_iff₀ h).mp hn
  have le : (n : ℝ) * L ≤ a n := by
    clear lt hn
    induction n with
    | zero => simp [start]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact le_trans (add_le_add ih (step j)) (by linarith)
  exact lt.not_ge (le.trans (cap n))

theorem relative {L m e : ℝ} (he : 0 ≤ e) (hu : L ≤ 1)
    (bound : (1 - e) * L ≤ (1 + e) * m) : (L - m) / 2 ≤ e := by
  rcases le_total L m with h|h
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hu he,
      mul_le_mul_of_nonneg_left (h.trans hu) he]

theorem geometric {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (N : ℕ)
    (large : 1 / e ^ 2 ≤ (N : ℝ)) :
    (1 - e / 2) ^ (2 * N) ≤ e := by
  have small : 0 ≤ 1 - e / 2 := by linarith
  have le := one_add_mul_le_pow (show -2 ≤ e / 2 by linarith) (2 * N)
  have hi : (1 + (↑(2 * N) : ℝ) * (e / 2)) * e ≥ 1 := by
    push_cast
    nlinarith [(div_le_iff₀ (by positivity : 0 < e ^ 2)).mp large]
  have inv : ((1 - e / 2) * (1 + e / 2)) ^ (2 * N) ≤ 1 :=
    pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg e])
  rw [mul_pow] at inv
  exact le_of_mul_le_mul_right (inv.trans (hi.trans
    (mul_le_mul_of_nonneg_right le he.le) |>.trans_eq (mul_comm _ _).symm)) (by positivity)

variable {I : Type*} [Fintype I]

theorem rms (p x : I → ℝ) (r : ℝ) (hr : r ^ 2 = ∑ i, p i * x i ^ 2)
    (pos : 0 < r) :
    (∑ i, (p i * x i / r) * x i) = r ∧ ∑ i, p i * (x i / r) ^ 2 = 1 := by
  constructor
  · simp_rw [div_mul_eq_mul_div, mul_assoc, ← sq, ← sum_div, ← hr]
    field_simp
  · simp_rw [div_pow, ← mul_div_assoc, ← sum_div, ← hr]
    exact div_self (by positivity)

theorem midpoint {lo hi : ℝ} :
    let t := (lo + hi) / 2
    (lo - t) / 2 = (lo - hi) / 4 ∧ (t - hi) / 2 = (lo - hi) / 4 ∧
    ∀ u : ℝ, (lo - hi) / 4 ≤ max ((lo - u) / 2) ((u - hi) / 2) := by
  dsimp
  refine ⟨by ring, by ring, fun u => ?_⟩
  rcases le_total u ((lo + hi) / 2) with hu|hu
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem diamond {x y p : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ p) :
    |x + y| + |x - y| ≤ 2 * p := by
  rw [abs_le] at hx hy
  cases le_total (x + y) 0 with
  | inl h =>
    rw [abs_of_nonpos h]
    cases le_total (x - y) 0 with
    | inl g => rw [abs_of_nonpos g]; linarith
    | inr g => rw [abs_of_nonneg g]; linarith
  | inr h =>
    rw [abs_of_nonneg h]
    cases le_total (x - y) 0 with
    | inl g => rw [abs_of_nonpos g]; linarith
    | inr g => rw [abs_of_nonneg g]; linarith

end CHSH.Quantum.Shared.PathBound
