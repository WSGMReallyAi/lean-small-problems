module

public import LeanSmallProblems.CHSH.SpinStability

/-! # Approximate signed caps: control of the two possible corners -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Round

def q := Real.sqrt (1 / 2)
lemma qpos : 0 < q := by unfold q; positivity
lemma qsq : q ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
def τ (h : ℝ) := 4 * q * h
def loss (h : ℝ) := h + √(2 * τ h) + τ h

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : J → E} {x y z : E} {h : ℝ}

def Local (n : J → E) (h : ℝ) :=
  ∀ F : Finset J, F.card ≤ 4 →
    ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ i ∈ F, q - h ≤ |⟪n i, z⟫|

def Floor (n : J → E) (h : ℝ) :=
  ∃ z : E, ‖z‖ ≤ 1 ∧ ∀ i, q - h ≤ |⟪n i, z⟫|

lemma neg_unit (hx : ⟪x, x⟫ = 1) : ⟪-x, -x⟫ = 1 := by
  rw [inner_neg_left, inner_neg_right, neg_neg, hx]

lemma anchored {F : Finset J} (a : J) (ha : a ∈ F) (localFit : Local n h)
    (size : F.card ≤ 4) :
    ∃ z : E, ‖z‖ ≤ 1 ∧ q - h ≤ ⟪n a, z⟫ ∧ ∀ i ∈ F, q - h ≤ |⟪n i, z⟫| := by
  obtain ⟨z, hz, fit⟩ := localFit F size
  have low := fit a ha
  rcases le_total 0 ⟪n a, z⟫ with p | p
  · exact ⟨z, hz, by rwa [abs_of_nonneg p] at low, fit⟩
  rw [abs_of_nonpos p] at low
  exact ⟨-z, by simpa, by rwa [inner_neg_right], fun i hi => by simpa using fit i hi⟩

lemma near_corner (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (hz : ‖z‖ ≤ 1)
    (lo : q - h ≤ ⟪x, z⟫) (lo' : q - h ≤ ⟪y, z⟫) :
    ‖z - q • (x + y)‖ ^ 2 ≤ ⟪x, y⟫ + τ h := by
  have hn : ⟪z, z⟫ ≤ 1 := by rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, real_inner_comm x z, real_inner_comm y z,
    real_inner_comm x y, hx, hy, τ]
  have lb := mul_le_mul_of_nonneg_left (add_le_add lo lo') qpos.le
  linarith only [hn, lb, qsq, congrArg (fun a => a * ⟪x, y⟫) qsq]

lemma move (hx : ⟪x, x⟫ = 1) (y z : E) :
    |⟪x, y⟫| - |⟪x, z⟫| ≤ ‖y - z‖ := by
  apply le_trans (abs_sub_abs_le_abs_sub _ _)
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [Paper.inner_unit.mp hx, one_mul])

def corner (h : ℝ) (x y : E) := (1 + τ h)⁻¹ • q • (x + y)

lemma corner_control (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (hxy : |⟪x, y⟫| ≤ τ h) :
    ‖corner h x y‖ ≤ 1 ∧ ‖q • (x + y) - corner h x y‖ ≤ τ h := by
  have ht := (abs_nonneg _).trans hxy
  have hu : ‖q • (x + y)‖ ≤ 1 + τ h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, inner_add_right, real_inner_comm x y, hx, hy,
      ← mul_assoc, ← sq, qsq]
    nlinarith [le_abs_self ⟪x, y⟫]
  have hc : ‖corner h x y‖ ≤ 1 := by
    rw [corner, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact hu
  have eq : q • (x + y) - corner h x y = τ h • corner h x y := by
    apply sub_eq_iff_eq_add.mpr
    conv_rhs => rhs; rw [← one_smul ℝ (corner h x y)]
    rw [← add_smul, corner, smul_smul, add_comm (τ h),
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact ⟨hc, mul_le_of_le_one_right ht hc⟩

theorem near_pair (unit : ∀ i, ⟪n i, n i⟫ = 1) (localFit : Local n h)
    (a b : J) (ab : |⟪n a, n b⟫| ≤ τ h) : Floor n (loss h) := by
  classical
  by_contra bad
  have miss (v : E) (hv : ⟪v, v⟫ = 1) (av : |⟪n a, v⟫| ≤ τ h) :
      ∃ i, ∀ z : E, ‖z‖ ≤ 1 → q - h ≤ ⟪n a, z⟫ → q - h ≤ ⟪v, z⟫ →
        ¬ q - h ≤ |⟪n i, z⟫| := by
    obtain ⟨hc, he⟩ := corner_control (unit a) hv av
    obtain ⟨i, hi⟩ := not_forall.mp (fun fit => bad ⟨_, hc, fit⟩)
    refine ⟨i, fun z hz lo lo' p => hi ?_⟩
    have h₁ := near_corner (unit a) hv hz lo lo'
    have h₂ := (le_abs_self _).trans av
    have h₃ : ‖z - q • (n a + v)‖ ≤ √(2 * τ h) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h₄ := norm_sub_le_norm_sub_add_norm_sub z (q • (n a + v)) (corner h (n a) v)
    unfold loss
    linarith only [move (unit i) z (corner h (n a) v), h₄, h₃, he, p]
  obtain ⟨i, hi⟩ := miss _ (unit b) ab
  obtain ⟨j, hj⟩ := miss _ (neg_unit (unit b)) (by simpa)
  let F : Finset J := {a, b, i, j}
  have size : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  obtain ⟨z, hz, ha, fit⟩ := anchored a (show a ∈ F by simp [F]) localFit size
  have hb := fit b (by simp [F])
  rw [le_abs] at hb
  rcases hb with p | p
  · exact hi z hz ha p (fit i (by simp [F]))
  exact hj z hz ha (by rw [inner_neg_left]; linarith) (fit j (by simp [F]))

end CHSH.Quantum.Round
