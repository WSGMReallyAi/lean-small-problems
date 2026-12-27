module
public import LeanSmallProblems.BlackHoles.RotationFloorShells

/-! # A scale-local criterion excluding a regular horizon
See notes/rotation-tree.md for the continuous radial arguments.
-/
@[expose] public section
noncomputable section
namespace RotationFloorTreeShield
open Real Finset Filter Topology

/-- x is half the scalar distance, S is the square-root drop, and the
potential height at entry is the unit. -/
theorem extra {p k u d r : ℝ} (pd : 0 < d) (_pr : 0 < r)
    (small : 64 * d ≤ 1) (shell : u ^ 2 + p ^ 2 = 1 + k ^ 2)
    (late : d * r ≤ 9 * p ^ 2) (memory : p ^ 2 ≤ 32 * d * k ^ 2) :
    1 + r / 1024 ≤ u ^ 2 := by
  have h : r ≤ 288 * k ^ 2 :=
    le_of_mul_le_mul_left (by linarith) pd
  nlinarith only [h, shell, memory, mul_le_mul_of_nonneg_right small (sq_nonneg k)]

theorem boost {u r : ℝ} (pu : 0 ≤ u) (pr : 0 < r) (ur : r ≤ 1)
    (h : 1 + r / 1024 ≤ u ^ 2) : 1 + r / 3072 ≤ u := by nlinarith

theorem tooFast {P S r : ℝ} (ps : 0 < S) (pr : 0 < r) (ur : r ≤ 1 / 10 ^ 6)
    (estimate : S * (1 - r ^ 2) * (1 + r / 6144) ≤ P) : S < P := by
  have h : 1 < (1 - r ^ 2) * (1 + r / 6144) := by
    nlinarith only [pr, mul_le_mul_of_nonneg_right ur pr.le,
      mul_le_mul_of_nonneg_right ur (sq_nonneg r)]
  rw [mul_assoc] at estimate
  exact (lt_mul_of_one_lt_right ps h).trans_le estimate

theorem next {d ρ H G S : ℝ} (pd : 0 < d) (pr : 0 < ρ)
    (ph : 0 ≤ H) (low : H ≤ 32 * d) (bound : S ≤ ρ / 1000)
    (transport : G ≤ 2 * H * S + 8 * (d * ρ)) :
    G ≤ 32 * (d * ρ) := by
  nlinarith only [transport, mul_le_mul_of_nonneg_left bound ph,
    mul_le_mul_of_nonneg_right low pr.le, mul_pos pd pr]

theorem first {H G S d : ℝ} (pd : 0 < d) (ph : 0 ≤ H) (low : H ≤ 1)
    (bound : S ≤ 10 * d) (transport : G ≤ 2 * H * S + 8 * d) :
    G ≤ 32 * d := by
  nlinarith only [pd, transport, mul_le_mul_of_nonneg_left bound ph,
    mul_le_mul_of_nonneg_right low pd.le]

/-- Arbitrarily long ancestral paths, with all intermediate side branches
included in the transport estimate. Index zero is the first genuine node. -/
theorem chain {H d ρ S : ℕ → ℝ} {n : ℕ} (start : H 0 ≤ 32 * d 0)
    (pd : ∀ i, 0 < d i) (pr : ∀ i, 0 < ρ i) (ph : ∀ i, 0 ≤ H i)
    (edge : ∀ i < n, d (i + 1) = d i * ρ i)
    (speed : ∀ i < n, S i ≤ ρ i / 1000)
    (transport : ∀ i < n, H (i + 1) ≤ 2 * H i * S i + 8 * d (i + 1)) :
    H n ≤ 32 * d n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have prev := ih (fun i h => edge i (by omega)) (fun i h => speed i (by omega))
      (fun i h => transport i (by omega))
    have bd := transport n (by omega)
    rw [edge n (by omega)] at bd ⊢
    exact next (pd n) (pr n) (ph n) prev (speed n (by omega)) bd

end RotationFloorTreeShield
