module
public import LeanSmallProblems.BlackHoles.RotationUniformResponse
public import LeanSmallProblems.BlackHoles.RotationMassControl

/-! # Prescribed data for the abstract normalized response system -/
@[expose] public section
noncomputable section
namespace RotationPrescribedData
open RotationRowLimit RotationDilation RotationUniformResponse RotationMassControl
open Filter Topology

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem charge_factor {I : Type*} [Fintype I] (G : I → I → ℝ) (q : I → ℝ)
    (m : ℝ) (g : I → E) :
    mix (matrix G q) (fun i => m ^ 2 • g i) = mix (matrix G (m • q)) g := by
  funext i
  apply Finset.sum_congr rfl
  intro l _
  rw [smul_smul]
  congr 1
  cases i <;> simp only [matrix, Pi.smul_apply, smul_eq_mul] <;> ring

/-- j and q are normalized by the prescribed mass M. The actual amplitudes
at the unit period use the unknown response m. The radius is independent of
the number of labels, their couplings, and the choice of positive M. -/
theorem prescribed [CompleteSpace E] {a : ℕ} (ha : 0 < a)
    {μ : P × E → ℝ} {F : P × E × E → E}
    (hm : AnalyticAt ℝ μ 0) (h1 : μ 0 = 1) (hf : AnalyticAt ℝ F 0)
    {cap : ℝ} (hcap : 0 < cap) :
    ∃ R ε : ℝ, 0 < ε ∧ ε ≤ R ∧ R ≤ cap ∧
      ∀ (I : Type) [Fintype I] (G : I → I → ℝ) (q : I → ℝ) (j : P) (M : ℝ),
        Rows (matrix G q) ε → ‖j‖ ≤ ε → 0 < M →
        ∃! x : Option I → E, ‖x‖ ≤ R ∧
          let m := μ (j, x none)
          0 < m ∧ mix (matrix G (m • q)) (fun i => F (sample j x i)) = x ∧
          ∃ s : ℝ, 0 < s ∧ s ^ a * m = M ∧
            s ^ a • (m • q) = M • q ∧
            s ^ (a + 1) • (m ^ exponent a • j) = M ^ exponent a • j := by
  let π : P × E × E →L[ℝ] P × E :=
    (ContinuousLinearMap.fst ℝ P (E × E)).prod
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ P (E × E)))
  have hπ : AnalyticAt ℝ μ (π 0) := by rwa [map_zero]
  have hpos : ∀ᶠ y in 𝓝 (0 : P × E), 0 < μ y :=
    hm.continuousAt.eventually (lt_mem_nhds (by rw [h1]; norm_num : (0 : ℝ) < μ 0))
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpos
  let H := fun z => μ (π z) ^ 2 • F z
  have hH : AnalyticAt ℝ H 0 := ((hπ.comp (π.analyticAt 0)).pow 2).smul hf
  obtain ⟨R, ε, _, he, heR, hR, sol⟩ := uniform hH (lt_min hr hcap)
  refine ⟨R, ε, he, heR, hR.trans (min_le_right ..), ?_⟩
  intro I _ G q j M hq hj hM
  have eq (x : Option I → E) :
      mix (matrix G q) (fun i => H (sample j x i)) =
      mix (matrix G (μ (j, x none) • q)) (fun i => F (sample j x i)) :=
    charge_factor G q (μ (j, x none)) (fun i => F (sample j x i))
  obtain ⟨x, ⟨hx, hfix⟩, hu⟩ := sol I (matrix G q) j hq hj
  have hp : 0 < μ (j, x none) := by
    apply hs
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact (max_le ((hj.trans heR)) ((norm_le_pi_norm x none).trans hx)).trans
      (hR.trans (min_le_left ..))
  obtain ⟨s, hsp, hsm, hsj⟩ := powers ha hM hp
  refine ⟨x, ⟨hx, hp, (eq x).symm.trans hfix, s, hsp, hsm, ?_, ?_⟩, ?_⟩
  · rw [smul_smul, hsm]
  · rw [smul_smul, hsj]
  · intro y hy
    exact hu y ⟨hy.1, (eq y).trans hy.2.2.1⟩

end RotationPrescribedData
