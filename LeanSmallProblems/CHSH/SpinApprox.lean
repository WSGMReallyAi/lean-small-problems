module

public import LeanSmallProblems.CHSH.SpinReview

/-!
# Approximation by scalar receivers in a narrow signed cap

Keep the original Clifford representation and change the unit vector.
Every correlation can be scaled by the same cap floor, with all replies
scalar. Neither the label family nor the direction span has to be finite.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

variable {E H I L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {o : L → I} {n : L → E} {z : E}

lemma Strategy.eigenvector (s : Strategy E H o) (hz : ⟪z, z⟫ = 1) :
    ∃ (v : H) (a : ℝ), ⟪v, v⟫ = 1 ∧ a ^ 2 = 1 ∧ s.A z v = a • v := by
  let x := s.w + s.A z s.w
  by_cases h : x = 0
  · exact ⟨s.w, -1, s.unit, by norm_num, by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right h⟩
  have fix : s.A z x = x := by
    unfold x
    rw [map_add, Tilt.square s.ha, hz, one_smul, add_comm]
  refine ⟨‖x‖⁻¹ • x, 1, ?_, by norm_num, by rw [map_smul, fix, one_smul]⟩
  rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow]

lemma Strategy.abs_entry (s : Strategy E H o) (unit : ∀ i, ⟪n i, n i⟫ = 1) (i : L) :
    |s.table n i| ≤ 1 := by
  have cs := real_inner_mul_inner_self_le (s.A (n i) s.w) (s.B i s.w)
  rw [s.ha.data.diag s.w, unit, s.unit, one_mul, one_mul] at cs
  have h := cs.trans (((s.hb i).bound s.w).trans_eq s.unit)
  exact le_of_sq_le_sq (by rw [sq_abs, one_pow, sq]; exact h) zero_le_one

/-- Sign choices are absorbed into scalar replies, including at zero. -/
theorem Strategy.scalar_approx (s : Strategy E H o) (unit : ∀ i, ⟪n i, n i⟫ = 1)
    (hz : ⟪z, z⟫ = 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (cap : ∀ i, p ≤ |⟪z, n i⟫|) :
    ∃ q : Strategy E H o, q.A = s.A ∧ (∀ i, Scalar (q.B i)) ∧
      (∀ i, q.table n i = p * s.table n i) ∧
      ∀ i, |s.table n i - q.table n i| ≤ 1 - p := by
  obtain ⟨v, a, hv, ha, he⟩ := s.eigenvector hz
  have avail (i : L) : |p * s.table n i| ≤ |⟪s.A (n i) v, v⟫| := by
    have mag : |a| = 1 := by rw [← Real.sqrt_sq_eq_abs, ha, Real.sqrt_one]
    rw [Tilt.diag s.ha he ha, hv, mul_one, abs_mul, abs_mul, mag, one_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp (s.abs_entry unit i)).trans (cap i)
  choose B sc obs val using fun i => scalar_response v (s.A (n i) v) (avail i)
  let q : Strategy E H o :=
    ⟨s.A, B, v, hv, s.ha, obs, fun i x => ((sc i).comm (s.A x)).symm,
      fun i j _ => (sc i).comm (B j)⟩
  have eq (i) : q.table n i = p * s.table n i := val i
  refine ⟨q, rfl, sc, eq, fun i => ?_⟩
  rw [eq, ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp')]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hp') (s.abs_entry unit i)

end CHSH.Quantum.Spin
