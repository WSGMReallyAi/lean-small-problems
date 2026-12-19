module

public import LeanSmallProblems.GillResidual
public import LeanSmallProblems.GillFourier

/-! Finite-time periodicity in the induced supremum norm, uniformly over all times. -/

@[expose] public section
noncomputable section
namespace Gill.Power
open Matrix
variable {k : ℕ} {P : Fin k → Fin k → ℝ}

private theorem coefficient (T R : Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ)
    (r : Fin k) (t : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ s ∈ Finset.range (2 * t + 1), z^s * (R *ᵥ (T^s *ᵥ v)) r‖ ≤ M) :
    (t + 1 : ℝ) * ‖(R *ᵥ (T^t *ᵥ v)) r‖ ≤ k * M := by
  let A := Matrix.of fun (i : Fin (t + 1)) j => (R * T^i.val) r j
  let B := Matrix.of fun i (j : Fin (t + 1)) => (T^(t - j.val) *ᵥ v) i
  apply Fourier.central (fun s => (R *ᵥ (T^s *ᵥ v)) r) A B _ hm bound
  intro i j
  change ((R * T^i.val) *ᵥ (T^(t - j.val) *ᵥ v)) r = _
  rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_add, show i.val+(t - j.val) =
    t + i.val - j.val by omega, mulVec_mulVec]

/-- For any k-state stochastic matrix the same list works at all times,
for all complex columns, and for every positive multiple of the list lcm. -/
theorem common_period (st : Stoch P) (hk : 0 < k) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧ ∀ d : ℕ, L.lcm ∣ d → 0 < d →
      ∀ (t : ℕ) (v : Fin k → ℂ),
        ‖(mat P ^ t * (mat P ^ d - 1)) *ᵥ v‖ ≤
          1794 * (k : ℝ) ^ 7 * d / (t + 1) * ‖v‖ := by
  obtain ⟨L,sz,lp,h⟩ := residual st hk
  refine ⟨L,sz,lp,?_⟩
  intro d hd hp t v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro r
  have b := coefficient (mat P) (mat P ^ d - 1) v r t (by positivity)
    (polynomial st (by positivity) (h d hd hp) v r (2 * t + 1))
  rw [mulVec_mulVec, sub_mul, one_mul, ← pow_add, Nat.add_comm d t] at b
  rw [mul_sub, mul_one, ← pow_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The 8193 estimate in the analytic remark also follows from the
sharper finite proof, without a rational-function derivative inequality. -/
theorem common_period_8193 (st : Stoch P) (hk : 0 < k) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧ ∀ d : ℕ, L.lcm ∣ d → 0 < d →
      ∀ (t : ℕ) (v : Fin k → ℂ),
        ‖(mat P ^ t * (mat P ^ d - 1)) *ᵥ v‖ ≤
          8193 * (k : ℝ) ^ 7 * d / (t + 1) * ‖v‖ := by
  obtain ⟨L,sz,hp,h⟩ := common_period st hk
  refine ⟨L,sz,hp,fun d hd pd t v => (h d hd pd t v).trans ?_⟩
  gcongr
  norm_num

end Gill.Power
