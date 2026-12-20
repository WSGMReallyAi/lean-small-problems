module

public import LeanSmallProblems.CHSH.TensorState

/-!
# A four-axis obstruction with a closed cap and two real receiver qubits

Every correlation is exactly 320 / (36 √8 √19). The scalar or single-owner
budget forces the square of a common correlation to be at most one half.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open OnePoint
namespace CHSH.Quantum.Spin

set_option synthInstance.maxSize 4096

def sign (s : Bool) : ℝ := if s then √3 else -√3

lemma sign_sq (s : Bool) : sign s ^ 2 = 3 := by
  unfold sign
  split <;> simp [Real.sq_sqrt]

def center : Axis := axis 1 0 0 0
def left (s : Bool) : Axis := (√8)⁻¹ • axis 2 1 (sign s) 0
def right (s : Bool) : Axis := (√8)⁻¹ • axis 2 (-1) 0 (sign s)

abbrev Label := Bool × Bool
def n (j : Label) := if j.1 then left j.2 else right j.2

def B (j : Label) : Op State :=
  if j.1 then bob (4 / √19) (sign j.2 / √19) else charlie (4 / √19) (sign j.2 / √19)

lemma axis_dot (p q c d : ℝ) (x : Axis) :
    ⟪axis p q c d, x⟫ = x.fst*p + x.snd.fst*q + x.snd.snd.fst*c + x.snd.snd.snd*d := by
  change x.fst*p + (x.snd.fst*q + (x.snd.snd.fst*c + x.snd.snd.snd*d)) = _
  ring

lemma center_unit : ‖center‖ = 1 := by
  have e : ⟪center, center⟫ = 1 := by simp only [center, axis_dot]; norm_num [axis]
  rw [real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg center]

lemma n_unit (j : Label) : ⟪n j, n j⟫ = 1 := by
  unfold n
  split <;>
    simp only [left, right, real_inner_smul_left, real_inner_smul_right, axis_dot] <;>
    simp only [axis, WithLp.toLp_fst, WithLp.toLp_snd, fst, snd, ← sq] <;>
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num), sign_sq] <;> norm_num

lemma cap_center (j : Label) : 1 / 2 ≤ ⟪n j, center⟫ ^ 2 := by
  unfold n
  split <;>
    simp only [left, right, center, real_inner_smul_left, axis_dot, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)] <;> norm_num [axis]

lemma B_obs (j : Label) : Observable (B j) := by
  have e : (4 / √19)^2 + (sign j.2 / √19)^2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), sign_sq]
    norm_num
  unfold B
  split
  · exact pauli_obs e
  · exact lift_obs (pauli_obs e)

lemma AB (j : Label) (x : Axis) : Function.Commute (A x) (B j) := by
  unfold B
  split
  · exact commute (lift (gamma x)) _ _
  · exact lift_commute (commute (gamma x) _ _)

lemma BC (i j : Label) (ne : i.1 ≠ j.1) : Function.Commute (B i) (B j) := by
  unfold B
  by_cases h : i.1 = true
  · rw [ite_eq_left h, ite_eq_right (fun g => ne (h.trans g.symm))]
    exact (commute _ _ _).symm
  have g : j.1 = true := by simp_all
  rw [ite_eq_right h, ite_eq_left g]
  exact commute _ _ _

def value := 320 / (36 * √8 * √19)

lemma score (j : Label) : ⟪A (n j) psi, B j psi⟫ = value := by
  have pos : 0 < √19 := by positivity
  have pos' : 0 < √8 := by positivity
  simp only [psi, map_smul, real_inner_smul_left, real_inner_smul_right]
  unfold n B
  split <;>
    simp only [left, right, map_smul, LinearMap.smul_apply, real_inner_smul_left, raw_bob,
      raw_charlie, value] <;>
    field_simp <;> nlinarith only [sign_sq j.2]

lemma value_gap : 1 / 2 < value ^ 2 := by
  unfold value
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

lemma flag_limit (k : OnePoint Bool) : Cap.flag k true + Cap.flag k false ≤ 1 := by
  by_cases h : k = ↑true
  · rw [Cap.flag_eq h, Cap.flag_ne (show k ≠ ↑false by simp [h])]
    norm_num
  rw [Cap.flag_ne h, zero_add]
  by_cases g : k = ↑false
  · rw [Cap.flag_eq g]
  rw [Cap.flag_ne g]
  norm_num

lemma frame (x : Axis) :
    ⟪left true, x⟫^2 + ⟪left false, x⟫^2 +
    ⟪right true, x⟫^2 + ⟪right false, x⟫^2 ≤ 2 * ‖x‖^2 := by
  have eq : ‖x‖^2 = x.fst^2 + (x.snd.fst^2 + (x.snd.snd.fst^2 + x.snd.snd.snd^2)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sq]
    rfl
  rw [eq]
  simp only [left, right, real_inner_smul_left, axis_dot, sign, ite_true, Bool.false_eq_true,
    ite_false, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linarith only [congrArg (fun a : ℝ => a * x.snd.snd.fst ^ 2) e,
    congrArg (fun a : ℝ => a * x.snd.snd.snd ^ 2) e,
    sq_nonneg x.snd.fst, sq_nonneg x.snd.snd.fst, sq_nonneg x.snd.snd.snd]

lemma exclude {t : ℝ} (high : 1 / 2 < t ^ 2) :
    ¬ Cap.Fits Prod.fst n (fun _ => t ^ 2) := by
  rintro ⟨k, x, hx, h⟩
  have p : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have b (s : Bool) : t ^ 2 ≤ ⟪left s, x⟫ ^ 2 + Cap.flag k true * (1 - ‖x‖ ^ 2) :=
    h (true, s)
  have c (s : Bool) : t ^ 2 ≤ ⟪right s, x⟫ ^ 2 + Cap.flag k false * (1 - ‖x‖ ^ 2) :=
    h (false, s)
  linarith only [b true, b false, c true, c false, frame x, high,
    mul_le_mul_of_nonneg_right (flag_limit k) p]

theorem obstruction :
    Rank.Clifford A ∧ ⟪psi, psi⟫ = 1 ∧ (∀ j, Observable (B j)) ∧
    (∀ j x, Function.Commute (A x) (B j)) ∧
    (∀ i j, i.1 ≠ j.1 → Function.Commute (B i) (B j)) ∧
    (∀ j, ⟪n j, n j⟫ = 1) ∧ ‖center‖ = 1 ∧ (∀ j, 1 / 2 ≤ ⟪n j, center⟫ ^ 2) ∧
    ¬ ∃ (k : OnePoint Bool) (x : Axis), Balance.Branch n (fun j => k = ↑j.1)
      (fun j => ⟪A (n j) psi, B j psi⟫) x := by
  refine ⟨cl, psi_unit, B_obs, AB, BC, n_unit, center_unit, cap_center, ?_⟩
  simp only [score]
  exact fun h => exclude value_gap ((Cap.fits_iff Prod.fst n (fun _ => value)).mpr h)

end CHSH.Quantum.Spin
