module
public import LeanSmallProblems.BlackHoles.RotationConvergence

/-! # A posteriori Taylor radius with a bounded approximate left inverse
The forcing direction need not be balanced. The linearized operator is
a compact perturbation of an isomorphism. No bound on its exact inverse
and no analyticity of a solution are assumed. -/

@[expose] public section
noncomputable section
namespace RotationCertificate
open RotationSeries Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The sign convention is F(z) = A z - ∑ Pₖ(z,...,z). -/
def Expansion (F : X → Y) (A : X →L[ℝ] Y) (P : FormalMultilinearSeries ℝ X Y)
    (R : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ R → HasSum (fun k => if 2 ≤ k then P k (fun _ => z) else 0) (A z - F z)

def Cost (Q : Series X) (R U : ℝ) : Prop :=
  ∀ N, ∑ k ∈ Icc 2 N, ‖Q k‖ * R ^ k ≤ U * R ^ 2

variable {R U b ν E r : ℝ}

theorem shrink {Q : Series X} (hc : Cost Q R U) (hb : 0 ≤ b) (hr : 0 < R)
    (hle : b ≤ R) : Cost Q b U := by
  intro N
  have h := mul_le_mul_of_nonneg_left (hc N) (sq_nonneg b)
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hh := (mem_Icc.mp hk).1
  have he : k = 2 + (k - 2) := by omega
  rw [he, pow_add, pow_add]
  have ht := pow_le_pow_left₀ hb hle (k - 2)
  convert mul_le_mul_of_nonneg_left ht
    (show 0 ≤ R ^ 2 * ‖Q (2 + (k - 2))‖ * b ^ 2 by positivity) using 1 <;> ring

variable {A : X →L[ℝ] Y} {B : Y →L[ℝ] X} {P : FormalMultilinearSeries ℝ X Y}

/-- ν = 1 - δ, where δ bounds the defect of the preconditioner B. -/
def Margin (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) (ν : ℝ) : Prop :=
  ∀ z, ‖z - B (A z)‖ ≤ (1 - ν) * ‖z‖

theorem lower (hm : Margin A B ν) (z : X) : ν * ‖z‖ ≤ ‖B (A z)‖ := by
  linarith [hm z, norm_le_norm_sub_add z (B (A z))]

theorem inverse_bound (hm : Margin A B ν) (M : X ≃L[ℝ] Y)
    (he : M.toContinuousLinearMap = A) (y : Y) : ν * ‖M.symm y‖ ≤ ‖B y‖ := by
  have h := lower hm (M.symm y)
  rw [← he, ContinuousLinearEquiv.coe_coe, M.apply_symm_apply] at h
  exact h

theorem transfer (hν : 0 < ν) (hm : Margin A B ν) (M : X ≃L[ℝ] Y)
    (he : M.toContinuousLinearMap = A) (P : FormalMultilinearSeries ℝ X Y) (k : ℕ) :
    ν * ‖M.symm.toContinuousLinearMap.compFormalMultilinearSeries P k‖ ≤
    ‖B.compFormalMultilinearSeries P k‖ := by
  rw [mul_comm, ← le_div_iff₀ hν]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hν, mul_comm]
  exact (inverse_bound hm M he (P k x)).trans ((B.compFormalMultilinearSeries P k).le_opNorm x)

theorem budget (hν : 0 < ν) (hm : Margin A B ν) (M : X ≃L[ℝ] Y)
    (he : M.toContinuousLinearMap = A) (f : Y) (hf : ‖B f‖ ≤ E)
    (hc : Cost (B.compFormalMultilinearSeries P) b U) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hs : r * E + U * b ^ 2 ≤ ν * b) :
    Budget (M.symm.toContinuousLinearMap.compFormalMultilinearSeries P) (M.symm f) r b := by
  intro N
  apply le_of_mul_le_mul_left _ hν
  rw [mul_add, mul_left_comm, mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((inverse_bound hm M he f).trans hf) hr)
    (le_trans ?_ (hc N))).trans hs
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (transfer hν hm M he P k) (by positivity)

def width (R U ν : ℝ) := min R (ν / (2 * U))
def radius (R U ν E : ℝ) := (ν * width R U ν - U * width R U ν ^ 2) / E

theorem radius_pos (hR : 0 < R) (hU : 0 < U) (hν : 0 < ν) (hE : 0 < E) :
    0 < radius R U ν E := by
  have hb : 0 < width R U ν := by unfold width; positivity
  have hu : width R U ν * (2 * U) ≤ ν :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  apply div_pos _ hE
  nlinarith [mul_le_mul_of_nonneg_right hu hb.le, mul_pos hν hb]

theorem optimal (hU : 0 < U) (hE : 0 < E) (h : b ≤ R) (hs : r * E + U * b ^ 2 ≤ ν * b) :
    r ≤ radius R U ν E := by
  rw [radius, le_div_iff₀ hE]
  rcases le_total R (ν / (2 * U)) with h1|h1
  · rw [width, min_eq_left h1]
    have ha := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha),
      mul_nonneg hU.le (sq_nonneg (R - b))]
  · rw [width, min_eq_right h1]
    have hh := mul_nonneg hU.le (sq_nonneg (b - ν / (2 * U)))
    have he : 2 * U * (ν / (2 * U)) = ν := by field_simp
    linarith [congrArg (fun x => x * b) he, congrArg (fun x => x * (ν / (2 * U))) he]


/-- The Banach-space radius estimate, with the error for every truncation.
The actual inverse M is obtained from compactness and the margin test. -/
theorem certified [CompleteSpace X] {F : X → Y} (hex : Expansion F A P R)
    (T : X ≃L[ℝ] Y) (hk : IsCompactOperator (T.toContinuousLinearMap - A))
    (hm : Margin A B ν) (hc : Cost (B.compFormalMultilinearSeries P) R U)
    (f : Y) (hf : ‖B f‖ ≤ E) (hR : 0 < R) (hU : 0 < U) (hν : 0 < ν) (hE : 0 < E) :
    ∃ M : X ≃L[ℝ] Y, M.toContinuousLinearMap = A ∧
      let x := coeff (M.symm.toContinuousLinearMap.compFormalMultilinearSeries P) (M.symm f)
      let r := radius R U ν E
      let b := width R U ν
      ∀ t : ℝ, |t| < r →
        Summable (fun n => ‖t ^ n • x n‖) ∧ ‖value x t‖ ≤ b ∧ F (value x t) = t • f ∧
        ∀ N, ‖value x t - trunc x t N‖ ≤ (|t| / r) ^ (N + 1) * b := by
  have hz (z : X) (h : A z = 0) : z = 0 := by
    have h1 := lower hm z
    rw [h, map_zero, norm_zero] at h1
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hν) (norm_nonneg _))
  obtain ⟨M, he⟩ := RotationConvergence.linear_inverse A T hk hz
  refine ⟨M, he, ?_⟩
  intro x r b t ht
  have hr : 0 < r := radius_pos hR hU hν hE
  have hb : 0 ≤ b := by unfold b width; positivity
  have hle : b ≤ R := min_le_left _ _
  have hs : r * E + U * b ^ 2 ≤ ν * b := by
    unfold r radius
    rw [div_mul_cancel₀ _ hE.ne', sub_add_cancel]
  have hg := budget hν hm M he f hf (shrink hc hb hR hle) hb hr.le hs
  have H := coeff_recurs (M.symm.toContinuousLinearMap.compFormalMultilinearSeries P) (M.symm f)
  have hu : ‖value x t‖ ≤ b := by
    apply le_of_tendsto (H.limit hr hb hg ht.le).norm
    exact Filter.Eventually.of_forall fun N =>
      (norm_trunc _ hr ht.le N).trans (H.mass_bound hr.le hb hg N)
  refine ⟨H.absolute hr hb hg ht.le, hu, ?_, H.error hr hb hg ht.le⟩
  have hsum : HasSum
      (force (M.symm.toContinuousLinearMap.compFormalMultilinearSeries P) (value x t))
      (M.symm (A (value x t) - F (value x t))) := by
    refine (M.symm.toContinuousLinearMap.hasSum (hex _ (hu.trans hle))).congr_fun ?_
    intro k
    simp only [force]
    split
    · rfl
    · exact (map_zero M.symm.toContinuousLinearMap).symm
  have heq := H.solves hr hb hg ht
  rw [hsum.tsum_eq, map_sub, ← he, ContinuousLinearEquiv.coe_coe, M.symm_apply_apply] at heq
  apply M.symm.injective
  rw [map_smul]
  change value x t = t • M.symm f + (value x t - M.symm (F (value x t))) at heq
  exact add_right_cancel (b := value x t - M.symm (F (value x t)))
    (by rw [add_sub_cancel, ← heq])

end RotationCertificate
