module
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Charge, angular momentum and a positive horizon root for the boosted seed -/
@[expose] public section
noncomputable section
namespace RotationBoostSeed
open Real

variable {P : Type*} [Fintype P]

def boost (m q : ℝ) : ℝ := arsinh (4 * q / m) / 2

theorem charge {m : ℝ} (hm : 0 < m) (q : ℝ) :
    m * sinh (boost m q) * cosh (boost m q) / 2 = q := by
  have h : 2 * boost m q = arsinh (4 * q / m) := by unfold boost; ring
  have he : sinh (2 * boost m q) = 4 * q / m := by rw [h, sinh_arsinh]
  rw [sinh_two_mul, eq_div_iff hm.ne'] at he
  linarith

def mass (J : P → ℝ) : ℝ := 2 ^ Fintype.card P + 1 + ∑ i, |J i|

theorem margin (J : P → ℝ) : 2 ^ Fintype.card P < mass J := by
  unfold mass
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (J i))]

theorem large (J : P → ℝ) : 1 < mass J := by
  exact lt_of_le_of_lt (one_le_pow₀ (by norm_num)) (margin J)

def spin (J : P → ℝ) (u : ℝ) (i : P) := J i / (mass J * cosh u)

theorem angular (J : P → ℝ) (u : ℝ) (i : P) :
    mass J * spin J u i * cosh u = J i := by
  have hm : 0 < mass J := by linarith [large J]
  unfold spin
  have h := cosh_pos u
  field_simp

theorem bound (J : P → ℝ) (u : ℝ) (i : P) : |spin J u i| < 1 := by
  have hm : 0 < mass J := by linarith [large J]
  have h : |J i| < mass J := by
    have ht : |J i| ≤ ∑ j, |J j| := Finset.single_le_sum (f := fun j => |J j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    unfold mass
    linarith [show (0 : ℝ) < 2 ^ Fintype.card P by positivity]
  rw [spin, abs_div, abs_of_pos (mul_pos hm (cosh_pos u)), div_lt_iff₀ (mul_pos hm (cosh_pos u))]
  nlinarith [one_le_cosh u]

def delta (a : P → ℝ) (m : ℝ) (e : ℕ) (r : ℝ) :=
  (∏ i, (r ^ 2 + a i ^ 2)) - m * r ^ e

theorem negative (J : P → ℝ) (u : ℝ) (e : ℕ) :
    delta (spin J u) (mass J) e 1 < 0 := by
  have h : (∏ i, ((1:ℝ) ^ 2 + spin J u i ^ 2)) ≤ ∏ _i : P, (2:ℝ) := by
    apply Finset.prod_le_prod₀ (by intros; positivity)
    intro i _
    have hi := abs_lt.mp (bound J u i)
    nlinarith [hi.1, hi.2]
  simp only [Finset.prod_const, Finset.card_univ] at h
  rw [delta, one_pow e, mul_one]
  exact sub_neg.mpr (h.trans_lt (margin J))

theorem outside (a : P → ℝ) {m r : ℝ} (hm : 1 < m) (hr : m < r)
    {e : ℕ} (he : e < 2 * Fintype.card P) : 0 < delta a m e r := by
  have h : 1 < r := hm.trans hr
  have hl : (∏ _i : P, r ^ 2) ≤ ∏ i, (r ^ 2 + a i ^ 2) :=
    Finset.prod_le_prod₀ (by intros; positivity) (by intro i _; linarith [sq_nonneg (a i)])
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at hl
  have hp := pow_le_pow_right₀ h.le (show e + 1 ≤ 2 * Fintype.card P from he)
  rw [pow_succ] at hp
  have hr' : 0 < r := by linarith
  exact sub_pos.mpr (lt_of_lt_of_le (by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left hr (by positivity)) (hp.trans hl))

theorem horizon (J : P → ℝ) (u : ℝ) {e : ℕ} (he : e < 2 * Fintype.card P) :
    ∃ r : ℝ, 1 < r ∧ delta (spin J u) (mass J) e r = 0 := by
  let f := delta (spin J u) (mass J) e
  have hf : Continuous f := by unfold f delta; fun_prop
  have hl : f 1 < 0 := negative J u e
  have hh : 0 < f (mass J + 1) := outside _ (large J) (by linarith) he
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc
    (by linarith [large J] : (1:ℝ) ≤ mass J + 1) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f (mass J + 1)) from ⟨hl.le, hh.le⟩)
  exact ⟨r, lt_of_le_of_ne hr.1 (by intro h'; subst r; linarith), h⟩

theorem prescribe (J : P → ℝ) (q : ℝ) {e : ℕ} (he : e < 2 * Fintype.card P) :
    ∃ (m u : ℝ) (a : P → ℝ) (r : ℝ), 0 < m ∧
      m * sinh u * cosh u / 2 = q ∧ (∀ i, m * a i * cosh u = J i) ∧
      (∀ i, |a i| < 1) ∧ 1 < r ∧ delta a m e r = 0 := by
  obtain ⟨r, hr, hz⟩ := horizon J (boost (mass J) q) he
  have hm : 0 < mass J := by linarith [large J]
  exact ⟨mass J, _, _, r, hm, charge hm q, angular J _, bound J _, hr, hz⟩

theorem vector {I : Type*} [Fintype I] (J : P → ℝ) (Q : I → ℝ)
    (hQ : 0 < ∑ i, Q i ^ 2) {e : ℕ} (he : e < 2 * Fintype.card P) :
    ∃ (m u : ℝ) (a : P → ℝ) (r : ℝ) (c : I → ℝ), 0 < m ∧
      (∑ i, c i ^ 2) = 1 ∧ (∀ i, c i * (m * sinh u * cosh u / 2) = Q i) ∧
      (∀ i, m * a i * cosh u = J i) ∧ (∀ i, |a i| < 1) ∧ 1 < r ∧ delta a m e r = 0 := by
  let q := Real.sqrt (∑ i, Q i ^ 2)
  have hq : 0 < q := Real.sqrt_pos_of_pos hQ
  have hq' : q ^ 2 = ∑ i, Q i ^ 2 := Real.sq_sqrt hQ.le
  obtain ⟨m, u, a, r, hm, hc, hj, ha, hr, hz⟩ := prescribe J q he
  refine ⟨m, u, a, r, fun i => Q i / q, hm, ?_, ?_, hj, ha, hr, hz⟩
  · simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, hq', mul_inv_cancel₀ hQ.ne']
  intro i
  rw [hc, div_mul_cancel₀ _ hq.ne']

end RotationBoostSeed
