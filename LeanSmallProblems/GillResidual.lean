module

public import LeanSmallProblems.GillCycles
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Uniform residual and finite polynomial bounds for row-stochastic matrices. -/

@[expose] public section
noncomputable section
namespace Gill.Power
open Finset Matrix
variable {k : ℕ} {P : Fin k → Fin k → ℝ} {d : ℕ}

structure Stoch (P : Fin k → Fin k → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1

def mat (P : Fin k → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (P i j : ℂ)

theorem contract (st : Stoch P) (v : Fin k → ℂ) : ‖mat P *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖∑ j, (P i j : ℂ) * v j‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, P i j * ‖v‖ := by
      apply sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (st.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (st.nonneg i j)
    _ = _ := by rw [← sum_mul, st.row, one_mul]

theorem power_contract (st : Stoch P) (n : ℕ) (v : Fin k → ℂ) :
    ‖mat P ^ n *ᵥ v‖ ≤ ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (contract st _).trans ih

private theorem telescope (st : Stoch P) (z : ℂ) (hz : ‖z‖ = 1) (v : Fin k → ℂ) (n : ℕ) :
    ‖z ^ n • v - mat P ^ n *ᵥ v‖ ≤ n * ‖z • v - mat P *ᵥ v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', ← mulVec_mulVec, mul_smul, Nat.cast_succ, add_mul, one_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (z ^ n • (mat P *ᵥ v)) _).trans
    rw [← smul_sub, norm_smul, norm_pow, hz, one_pow, one_mul, ← mulVec_smul,
      ← mulVec_sub, add_comm]
    exact add_le_add_left ((contract st _).trans ih) _

private theorem unit_residual (st : Stoch P) (hk : 0 < k) (z : ℂ) (hz : ‖z‖ = 1)
    (v : Fin k → ℂ) (hv : ‖v‖ = 1)
    (phase : ‖z ^ d - 1‖ ≤ 8192 * (k : ℝ) ^ 6 * d * ‖z • v - mat P *ᵥ v‖) :
    ‖(mat P ^ d - 1) *ᵥ v‖ ≤ 8193 * (k : ℝ) ^ 6 * d * ‖z • v - mat P *ᵥ v‖ := by
  rw [sub_mulVec, one_mulVec]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z ^ d • v) _).trans
  rw [norm_sub_rev (mat P ^ d *ᵥ v), show z ^ d • v - v = (z ^ d - 1) • v by
    rw [sub_smul, one_smul], norm_smul, hv, mul_one]
  have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (d : ℝ) * ‖z • v - mat P *ᵥ v‖ ≤
      (k : ℝ) ^ 6 * (d * ‖z • v - mat P *ᵥ v‖) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ one)
  linarith [telescope st z hz v d]

/-- The list comes before the shift, the frequency and the test vector. -/
theorem residual (st : Stoch P) (hk : 0 < k) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧ ∀ d : ℕ, L.lcm ∣ d → 0 < d →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin k → ℂ,
      ‖(mat P ^ d - 1) *ᵥ v‖ ≤ 8193 * (k : ℝ) ^ 6 * d * ‖z • v - mat P *ᵥ v‖ := by
  obtain ⟨L,sz,pos,ph⟩ := Phase.periods P hk
  refine ⟨L,sz,pos,?_⟩
  intro d hd hp z hz x
  by_cases zero : x = 0
  · simp [zero]
  let c : ℂ := (‖x‖ : ℂ)⁻¹
  have cp : 0 < ‖c‖ := by
    simp [c, norm_pos_iff.mpr zero]
  let v := c • x
  have hv : ‖v‖ = 1 := by
    rw [show v = c • x from rfl, norm_smul]
    simp [c, zero]
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have hi : ‖v i‖ = 1 := le_antisymm ((norm_le_pi_norm v i).trans_eq hv)
    (hv ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg (v i))).mpr (fun j => mx j (mem_univ j)))
  have a : Phase.Approx P z v ‖z • v - mat P *ᵥ v‖ :=
    ⟨st.nonneg, st.row, fun j => (norm_le_pi_norm v j).trans_eq hv,
      fun j => norm_le_pi_norm (z • v - mat P *ᵥ v) j⟩
  have h := unit_residual st hk z hz v hv (ph d hd hp z v _ hz a ⟨i,hi⟩)
  unfold v at h
  rw [mulVec_smul, mulVec_smul, smul_comm z c, ← smul_sub, norm_smul, norm_smul,
    mul_left_comm _ ‖c‖] at h
  exact le_of_mul_le_mul_left h cp

/-- Finite resolvent identity, with no invertibility assumption. -/
private theorem endpoints (A : Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ) (z : ℂ) (n : ℕ) :
    let Q := ∑ s ∈ range n, z ^ s • (A ^ s *ᵥ v)
    Q - z • (A *ᵥ Q) = v - z ^ n • (A ^ n *ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [sum_range_succ, mulVec_add, smul_add, mulVec_smul, ← mul_smul, mulVec_mulVec,
      ← pow_succ', ← pow_succ']
    rw [add_sub_add_comm, ih]
    abel

theorem polynomial (st : Stoch P) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin k → ℂ,
      ‖(mat P ^ d - 1) *ᵥ v‖ ≤ C * ‖z • v - mat P *ᵥ v‖)
    (v : Fin k → ℂ) (i : Fin k) (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ s ∈ range n, z ^ s * ((mat P ^ d - 1) *ᵥ (mat P ^ s *ᵥ v)) i‖ ≤ C * (2 * ‖v‖) := by
  let Q := ∑ s ∈ range n, z ^ s • (mat P ^ s *ᵥ v)
  have e : ‖z⁻¹ • Q - mat P *ᵥ Q‖ ≤ 2 * ‖v‖ := by
    have nz : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    rw [← one_mul ‖_‖, ← hz, ← norm_smul, smul_sub, smul_inv_smul₀ nz]
    rw [show Q - z • (mat P *ᵥ Q) = _ from endpoints (mat P) v z n]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_pow, hz, one_pow, one_mul]
    linarith [power_contract st n v]
  have h := (norm_le_pi_norm _ i).trans ((bound z⁻¹ (by simp [hz]) Q).trans
    (mul_le_mul_of_nonneg_left e hc))
  simpa only [Q, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

end Gill.Power
