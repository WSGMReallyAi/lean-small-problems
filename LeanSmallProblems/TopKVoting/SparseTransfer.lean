module

public import LeanSmallProblems.TopKVoting.ReportFraction
public import LeanSmallProblems.TopKVoting.SharedWorld

/-! # Replication and padding estimates for the sparse variational problem -/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace TopKVoting.SparseTransfer

/-- N copies. In a foreign world the reference radius replaces every local
radius. The local loss occurs with probability 1/N², the coverage loss with
probability (N-1)/N². -/
theorem copies {N M X t L : ℝ} (hn : 1 ≤ N) (hm : 1 ≤ M) :
    3 - (1 + 2 * (((X + N - 1) / N - (L + (N - 1) * t) / N ^ 2) /
      ((M + N - 1) / N))) = 2 * (M - (X - t) + (L - t) / N) / (M + N - 1) := by
  have hp : 0 < N := by linarith
  have hq : 0 < M+N-1 := by linarith
  field_simp
  ring

/-- Explicit estimate for a floor-rounded replication count. -/
theorem rounding {N M X t L y v A : ℝ} (hn : 1 ≤ N) (hm : 1 ≤ M)
    (hy : 0 < y) (hv : y < v) (hr : v ≤ (N + 1) * y)
    (ha : M - (X - t) ≤ A) (ha' : 0 ≤ A) (hl : L - t ≤ M) :
    2 * (M - (X - t) + (L - t) / N) / (M + N - 1) / y ≤
      2 * (A + M * y / (v - y)) / (v - y) := by
  have hp : 0 < N := by linarith
  have ht : 0 < v-y := by linarith
  have h₁ : (L-t)/N ≤ M*y/(v-y) := by
    apply (div_le_div_of_nonneg_right hl hp.le).trans
    rw [div_le_div_iff₀ hp ht]
    nlinarith only [mul_le_mul_of_nonneg_left (show v-y ≤ N*y by linarith)
      (by linarith : 0 ≤ M)]
  have hd : v-y ≤ (M+N-1)*y := by nlinarith
  rw [div_div]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ha h₁)
    (by norm_num : (0:ℝ) ≤ 2)) (ht.le.trans hd)).trans
  have : 0 < M := by linarith
  exact div_le_div_of_nonneg_left (by positivity) ht hd

/-- Retained rows are scaled by c. Fresh names at the reference radius
absorb the missing mass with coverage at most εv each. -/
theorem padding {M B X g t c h v ε U : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (hv : 0 < v) (he : 0 ≤ ε)
    (hg : g ≤ 1) (hm : 1 ≤ M) (hu : M - g ≤ U)
    (hb : B - h ≤ M - 1) (ht : c * t ≤ X - g) :
    let M' := c * B + (1 - c * h)
    M' - (X - c * t) ≤ U + ε * v ∧ M' - (1 - ε * v) ≤ U + ε * v := by
  have hz := (mul_le_mul_of_nonneg_left hb hc.le).trans
    (mul_le_of_le_one_left (by linarith) hc')
  dsimp
  constructor <;> linarith [mul_nonneg he hv.le]

/-- Passing from all replication and extraction bounds to convergence of
the original envelope. The two hypotheses are the transfer directions. -/
theorem convergence (C : Set ℝ) {a : ℝ} (ha : IsGLB C a)
    (upper : ∀ b ∈ C, ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in 𝓝[>] 0,
      (3 - ReportFraction.F (1 - y)) / y < b + ε)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ y : ℝ in 𝓝[>] 0,
      ∃ b ∈ C, b < (3 - ReportFraction.F (1 - y)) / y + ε) :
    Tendsto (fun y => (3 - ReportFraction.F (1 - y)) / y) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [lower (a-l) (sub_pos.mpr hl)] with y hy
    obtain ⟨b,hb,hb'⟩ := hy
    linarith [ha.1 hb]
  · intro u hu
    obtain ⟨b,hb,hb'⟩ := ha.exists_between hu
    filter_upwards [upper b hb (u-b) (sub_pos.mpr hb'.2)] with y hy
    linarith

end TopKVoting.SparseTransfer
