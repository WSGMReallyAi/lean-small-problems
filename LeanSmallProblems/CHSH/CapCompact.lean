module

public import LeanSmallProblems.CHSH.CapTest
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# One common receiver and one common vector for all finite tests
Banach–Alaoglu supplies compactness even for nonseparable direction spaces.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set OnePoint InnerProductSpace
namespace CHSH.Quantum.Cap

variable {J I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (o : J → I) (n : J → E)

lemma minorant (x y : E) : 2 * ⟪x, y⟫ - ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := real_inner_self_nonneg (x := x - y)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  linarith

theorem glue [CompleteSpace E] (w : J → ℝ)
    (localFit : ∀ s : Finset J, Fits (fun j : s => o j) (fun j => n j) (fun j => w j)) :
    Fits o n w := by
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let K := (univ : Set (OnePoint I)) ×ˢ
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1)
  have hk : IsCompact K := isCompact_univ.prod (WeakDual.isCompact_closedBall _ _)
  let C := fun j => {p : OnePoint I × WeakDual ℝ E | ∀ y : E,
    w j ≤ (p.2 (n j)) ^ 2 + flag p.1 (o j) * (1 - (2 * p.2 y - ‖y‖ ^ 2))}
  have hc (j : J) : IsClosed (C j) := by
    simp only [C, ofPred_forall]
    have he (x : E) : Continuous (fun p : OnePoint I × WeakDual ℝ E => p.2 x) :=
      (WeakDual.eval_continuous x).comp continuous_snd
    refine isClosed_iInter fun y => isClosed_le continuous_const ?_
    exact ((he _).pow 2).add (((flag_cont (o j)).comp continuous_fst).mul
      (continuous_const.sub ((continuous_const.mul (he y)).sub continuous_const)))
  have finite (s : Finset J) : (K ∩ ⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨k, x, hx, h⟩ := localFit s
    refine ⟨(k, StrongDual.toWeakDual (toDual ℝ E x)), ⟨mem_univ _, ?_⟩, ?_⟩
    · change (toDual ℝ E x) ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
      simpa using hx
    rw [mem_iInter₂]
    intro j hj y
    change w j ≤ ⟪x, n j⟫ ^ 2 + flag k (o j) * (1 - (2 * ⟪x, y⟫ - ‖y‖ ^ 2))
    rw [real_inner_comm (n j) x]
    exact (h ⟨j, hj⟩).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (minorant x y) _) (flag_pos _ _)))
  obtain ⟨⟨k, f⟩, hkf, h⟩ := hk.inter_iInter_nonempty C hc finite
  let x := (toDual ℝ E).symm f.toStrongDual
  have ev (y : E) : f y = ⟪x, y⟫ := (toDual_symm_apply (𝕜 := ℝ)).symm
  have hf : f.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := hkf.2
  refine ⟨k, x, by simpa [x] using hf, fun j => ?_⟩
  have g : w j ≤ (f (n j)) ^ 2 + flag k (o j) * (1 - (2 * f x - ‖x‖ ^ 2)) :=
    mem_iInter.mp h j x
  rw [ev, ev, real_inner_comm (n j) x, real_inner_self_eq_norm_sq,
    show 2 * ‖x‖ ^ 2 - ‖x‖ ^ 2 = ‖x‖ ^ 2 by ring] at g
  exact g

variable [DecidableEq I]

theorem all_iff [CompleteSpace E] (t : J → ℝ) (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {z : E} (hz : ‖z‖ = 1) (fit : ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2) :
    (∃ (k : OnePoint I) (x : E), Balance.Branch n (fun j => k = ↑(o j)) t x) ↔
      ∀ s : Finset J, Tests (fun j : s => o j) (fun j => n j) (fun j => t j) := by
  rw [← fits_iff]
  constructor
  · rintro ⟨k, x, hx, h⟩ s
    exact necessary _ _ _ ⟨k, x, hx, fun j => h j⟩
  intro h
  apply glue
  intro s
  exact (finite_iff (fun j : s => o j) (fun j => n j) (fun j => t j) (fun j => unit j) hz
    (fun j => fit j)).mpr (h s)

omit [DecidableEq I] in
/-- No restriction on the cardinality of either index type or the state dimension. -/
theorem compress [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (unit : ∀ j, ⟪n j, n j⟫ = 1) {z : E} (hz : ‖z‖ = 1)
    (fit : ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : E →ₗ[ℝ] Op H} (ha : Rank.Clifford A)
    (B : J → Op H) (hb : ∀ j, Observable (B j))
    (ab : ∀ j x, Function.Commute (A x) (B j))
    (bc : ∀ i j, o i ≠ o j → Function.Commute (B i) (B j))
    (w : H) (hw : ⟪w, w⟫ = 1) :
    ∃ (k : OnePoint I) (x : E), Balance.Branch n (fun j => k = ↑(o j))
      (fun j => ⟪A (n j) w, B j w⟫) x := by
  classical
  apply (all_iff o n _ unit hz fit).mpr
  intro s μ hp bound per
  exact Rank.cap (fun j : s => o j) (fun j => n j) μ dim (fun j => unit j)
    hz (fun j => fit j) hp bound per ha (fun j => B j) (fun j => hb j)
    (fun j => ab j) (fun i j => bc i j) w hw


omit [DecidableEq I] in
def squares : Set (J → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ Fits o n w}

omit [DecidableEq I] in
theorem convex [CompleteSpace E] (unit : ∀ j, ⟪n j, n j⟫ = 1) {z : E} (hz : ‖z‖ = 1)
    (fit : ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2) : Convex ℝ (squares o n) := by
  classical
  have criterion (w : J → ℝ) (p : ∀ j, 0 ≤ w j) :
      Fits o n w ↔ ∀ s : Finset J, ∀ μ : s → ℝ, (∀ j, 0 ≤ μ j) →
        (∀ x, ∑ j, μ j * ⟪n j, x⟫ ^ 2 ≤ ‖x‖ ^ 2) →
        (∀ i, Rank.mass (fun j : s => o j) μ i ≤ 1) → ∑ j, μ j * w j ≤ 1 := by
    have h := all_iff o n (fun j => √(w j)) unit hz fit
    simpa only [← fits_iff, Tests, Real.sq_sqrt (p _)] using h
  rintro u ⟨pu, hu⟩ v ⟨pv, hv⟩ a b ha hb e
  have pw (j : J) : 0 ≤ (a • u + b • v) j :=
    add_nonneg (mul_nonneg ha (pu j)) (mul_nonneg hb (pv j))
  refine ⟨pw, (criterion _ pw).mpr ?_⟩
  intro s μ hp hm per
  have le := add_le_add
    (mul_le_mul_of_nonneg_left ((criterion _ pu).mp hu s μ hp hm per) ha)
    (mul_le_mul_of_nonneg_left ((criterion _ pv).mp hv s μ hp hm per) hb)
  simp only [mul_one, e, Finset.mul_sum] at le
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (μ _) a, mul_left_comm (μ _) b]
  exact le

/-- Duplicating the entire direction set once detects failure of the cap. -/
theorem duplicate_iff [CompleteSpace E] [Nonempty J] (unit : ∀ j, ⟪n j, n j⟫ = 1) :
    Convex ℝ (squares (Prod.fst : Bool × J → Bool) (fun p => n p.2)) ↔
      ∃ z : E, ‖z‖ = 1 ∧ ∀ j, 1 / 2 ≤ ⟪n j, z⟫ ^ 2 := by
  refine ⟨fun hc => ?_, fun ⟨z, hz, fit⟩ => convex _ _ (fun p => unit p.2) hz (fun p => fit p.2)⟩
  let w := fun b : Bool => fun p : Bool × J => flag ↑b p.1
  have mem (b : Bool) : w b ∈ squares Prod.fst (fun p => n p.2) :=
    ⟨fun j => flag_pos _ _, ↑b, 0, by simp, fun j => by simp [w]⟩
  obtain ⟨_, k, x, hx, h⟩ := hc (mem true) (mem false) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have other : ∃ b : Bool, k ≠ ↑b := by
    by_cases g : k = ↑true
    · exact ⟨false, by simp [g]⟩
    exact ⟨true, g⟩
  obtain ⟨b, hb⟩ := other
  have lower (j : J) : 1 / 2 ≤ ⟪n j, x⟫ ^ 2 := by
    have g := h (b, j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, flag_ne hb, zero_mul, add_zero] at g
    have eq : flag ↑true b + flag ↑false b = 1 := by
      simp [flag, indicator, OnePoint.some_eq_iff]
      split <;> simp_all
    linarith
  have pos : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro e
    have bnd := lower (Classical.arbitrary J)
    rw [e, inner_zero_right] at bnd
    norm_num at bnd
  refine ⟨‖x‖⁻¹ • x, ?_, fun j => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ pos.ne']
  rw [real_inner_smul_right, mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity)]
  nlinarith [lower j]

end CHSH.Quantum.Cap
