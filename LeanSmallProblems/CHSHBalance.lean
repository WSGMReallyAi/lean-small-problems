module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Tactic.Linarith

/-!
# A fixed receiver and scalar spectators
The axes may already have been reoriented. There are no finiteness assumptions.
The statements here concern the geometric witness, not the Clifford representation.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Balance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type*} {n : I → V}

/-- Reflect across the projection onto the common positive halfspaces. -/
theorem reflect [CompleteSpace V] (hn : ∀ i j, 0 ≤ ⟪n i, n j⟫) (r : V) :
    ∃ s : V, ‖s‖ ≤ ‖r‖ ∧ ∀ i, |⟪n i, r⟫| ≤ ⟪n i, s⟫ := by
  let K := {v : V | ∀ i, 0 ≤ ⟪n i, v⟫}
  have h0 : (0 : V) ∈ K := by simp [K]
  have hc : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_const.inner continuous_id)
  have hv : Convex ℝ K := by
    intro u hu v hv a b ha hb _ i
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩ hc.isComplete hv r
  have vari := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp h
  refine ⟨p + p - r, ?_, fun i => ?_⟩
  · have hz := vari 0 h0
    simp only [zero_sub, inner_neg_right, inner_sub_left] at hz
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_comm r p]
    linarith
  · have hi := vari (n i + p) (by
      intro j
      rw [inner_add_right]
      exact add_nonneg (hn j i) (hp j))
    rw [add_sub_cancel_right, real_inner_comm, inner_sub_right] at hi
    rw [inner_sub_right, inner_add_right, abs_le]
    constructor <;> linarith [hp i]

/-- The two inequalities of a fixed branch. The predicate k marks all its active labels. -/
def Branch (n : I → V) (k : I → Prop) (t : I → ℝ) (r : V) : Prop :=
  ‖r‖ ≤ 1 ∧ (∀ i, k i → t i ^ 2 + ‖r‖ ^ 2 - ⟪n i, r⟫ ^ 2 ≤ 1) ∧
    ∀ i, ¬ k i → |t i| ≤ |⟪n i, r⟫|

def Oriented (n : I → V) (k : I → Prop) (t : I → ℝ) (r : V) : Prop :=
  ‖r‖ ≤ 1 ∧ (∀ i, k i → t i ^ 2 + ‖r - ⟪n i, r⟫ • n i‖ ^ 2 ≤ 1) ∧
    ∀ i, ¬ k i → |t i| ≤ ⟪n i, r⟫

lemma perp (v r : V) (hv : ⟪v, v⟫ = 1) :
    ‖r - ⟪v, r⟫ • v‖ ^ 2 = ‖r‖ ^ 2 - ⟪v, r⟫ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hv, real_inner_comm v r]
  ring

variable {k : I → Prop} {t u : I → ℝ} {r s : V}

theorem orient [CompleteSpace V] (hn : ∀ i j, 0 ≤ ⟪n i, n j⟫)
    (hu : ∀ i, ⟪n i, n i⟫ = 1) :
    (∃ r, Branch n k t r) ↔ ∃ r, Oriented n k t r := by
  constructor
  · rintro ⟨v, hv, hk, ht⟩
    obtain ⟨p, hp, hi⟩ := reflect hn v
    refine ⟨p, hp.trans hv, fun i h => ?_, fun i h => (ht i h).trans (hi i)⟩
    rw [perp _ _ (hu i)]
    have hm := pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
    rw [sq_abs] at hm
    linarith [hk i h, pow_le_pow_left₀ (norm_nonneg _) hp 2]
  · rintro ⟨p, hp, hk, ht⟩
    refine ⟨p, hp, fun i h => ?_, fun i h => (ht i h).trans (le_abs_self _)⟩
    rw [add_sub_assoc, ← perp _ _ (hu i)]
    exact hk i h

lemma mix_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : ℝ) :
    (a * x + b * y)^2 ≤ a * x^2 + b * y^2 := by
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
    congrArg (fun z => z * (a * x^2 + b * y^2)) hab]

lemma mix_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (v w : V) :
    ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    using norm_add_le (a • v) (b • w)

lemma Oriented.mix (ht : Oriented n k t r) (hu : Oriented n k u s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Oriented n k (a • t + b • u) (a • r + b • s) := by
  refine ⟨(mix_norm ha hb r s).trans ?_, fun i hi => ?_, fun i hi => ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ht.1 ha, mul_le_mul_of_nonneg_left hu.1 hb]
  · let v := r - ⟪n i, r⟫ • n i
    let w := s - ⟪n i, s⟫ • n i
    have he : a • r + b • s - ⟪n i, a • r + b • s⟫ • n i = a • v + b • w := by
      simp only [inner_add_right, real_inner_smul_right, add_smul, mul_smul, v, w,
        smul_sub, sub_add_sub_comm]
    rw [he, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h := (pow_le_pow_left₀ (norm_nonneg _) (mix_norm ha hb v w) 2).trans
      (mix_sq ha hb hab ‖v‖ ‖w‖)
    unfold v w at *
    linarith only [h, mix_sq ha hb hab (t i) (u i), hab,
      mul_le_mul_of_nonneg_left (ht.2.1 i hi) ha, mul_le_mul_of_nonneg_left (hu.2.1 i hi) hb]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (ht.2.2 i hi) ha)
      (mul_le_mul_of_nonneg_left (hu.2.2 i hi) hb)

theorem convex_branch [CompleteSpace V] (hn : ∀ i j, 0 ≤ ⟪n i, n j⟫)
    (hu : ∀ i, ⟪n i, n i⟫ = 1) (k : I → Prop) :
    Convex ℝ {t | ∃ r, Branch n k t r} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨v, hv⟩ := (orient hn hu).mp hx
  obtain ⟨w, hw⟩ := (orient hn hu).mp hy
  exact (orient hn hu).mpr ⟨_, hv.mix hw ha hb hab⟩


section Weighted
variable [Fintype I] (μ : I → ℝ) [DecidablePred k]

/-- A dual certificate valid for every choice of the active receiver. -/
theorem weighted (hμ : ∀ i, 0 ≤ μ i) (hM : ∀ x : V, ∑ i, μ i * ⟪n i, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    (hk : ∑ i, (if k i then μ i else 0) ≤ 1)
    (ht : Branch n k t r) : ∑ i, μ i * t i ^ 2 ≤ 1 := by
  have hs : 0 ≤ 1 - ‖r‖ ^ 2 := by nlinarith [ht.1, norm_nonneg r]
  have step (i : I) : μ i * t i ^ 2 ≤ μ i * ⟪n i, r⟫ ^ 2 +
      (if k i then μ i else 0) * (1 - ‖r‖ ^ 2) := by
    by_cases hi : k i
    · rw [ite_eq_left hi, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2.1 i hi]) (hμ i)
    rw [ite_eq_right hi, zero_mul, add_zero]
    have h := pow_le_pow_left₀ (abs_nonneg _) (ht.2.2 i hi) 2
    rw [sq_abs, sq_abs] at h
    exact mul_le_mul_of_nonneg_left h (hμ i)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at he
  linarith [hM r, mul_le_mul_of_nonneg_right hk hs]

theorem cap_trace (hμ : ∀ i, 0 ≤ μ i) (hM : ∀ x : V, ∑ i, μ i * ⟪n i, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    {z : V} (hz : ‖z‖ = 1) (cap : ∀ i, 1 / 2 ≤ ⟪n i, z⟫ ^ 2) :
    ∑ i, μ i ≤ 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (cap i) (hμ i)
  rw [← Finset.sum_mul] at h
  have k' := hM z
  rw [hz] at k'
  linarith

end Weighted
end CHSH.Quantum.Balance
