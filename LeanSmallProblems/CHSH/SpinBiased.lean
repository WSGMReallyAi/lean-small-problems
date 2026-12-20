module

public import LeanSmallProblems.CHSH.SpinMixed

/-! # Unequal contact weights with approximate responses -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open CHSH.Quantum.Spin CHSH.Quantum.Contact OnePoint
namespace CHSH.Quantum.Bias
open Tilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy₁ (u v x : E) : ℝ := (31 * ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) / 32

def frame₁ (u v : E) (a b : ℝ) := (31 * a / 32) • u + (b / 32) • v

def PassAt (u v p q : E) (δ : ℝ) : Prop :=
  ∀ t, Spin.Feasible.{0} Prod.fst (Tilt.four u v p q) t →
    Error.Near δ Prod.fst (Tilt.four u v p q) t

variable {u v p q : E} {β δ : ℝ}

lemma soft_limit [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1)
    (hb : 0 < β) (hb' : β ≤ 1) (hd : 0 ≤ δ)
    (frame : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    {t : Label → ℝ} (bd : ∀ j, |t j| ≤ 1)
    (fit : Error.Near δ Prod.fst (Tilt.four u v p q) t) :
    31 / 16 * t (true, true) ^ 2 + 1 / 16 * t (true, false) ^ 2 +
      β * (t (false, true) ^ 2 + t (false, false) ^ 2) ≤ 2 + 8 * δ := by
  obtain ⟨_, ⟨K, g, sp, s, one, rfl⟩, err⟩ := fit
  let a := Tilt.four u v p q
  obtain ⟨k, x, hx, h⟩ := s.toFits (n := a) one unit
  have diff (j : Label) : t j ^ 2 ≤
      ⟪a j, x⟫ ^ 2 + Cap.flag k j.1 * (1 - ‖x‖ ^ 2) + 2 * δ := by
    have h₁ := abs_le.mp (bd j)
    have h₂ := abs_le.mp (s.abs_entry (n := a) unit j)
    have h₄ : |t j + s.table a j| ≤ 2 := abs_le.mpr (by constructor <;> linarith)
    have aux := mul_le_mul (err j) h₄ (abs_nonneg _) hd
    rw [← abs_mul, mul_comm, ← sq_sub_sq] at aux
    have l : t j ^ 2 - s.table a j ^ 2 ≤ δ * 2 := (le_abs_self _).trans aux
    linarith only [l, h j]
  have f := frame x
  unfold energy energy₁ at f
  have g := add_le_add le_rfl (mul_le_of_le_one_left (Cap.flag_pos k false) hb') |>.trans
    (flag_limit k)
  have e := mul_le_mul_of_nonneg_right g (show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith [norm_nonneg x])
  have h₁ := diff (true, true)
  have h₂ := diff (true, false)
  have h₃ := mul_le_mul_of_nonneg_left (diff (false, true)) hb.le
  have h₄ := mul_le_mul_of_nonneg_left (diff (false, false)) hb.le
  simp only [a, Tilt.four, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄, f, e, mul_le_of_le_one_left hd hb']

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : E →ₗ[ℝ] Op H}

lemma trial_unit [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1)
    (pass : PassAt u v p q δ) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β ≤ 1)
    (frame : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    {G : E →ₗ[ℝ] Op H} (g : Rank.Clifford G) (w : Space H) (hw : ⟪w, w⟫ = 1)
    (a b : Label → ℝ) :
    let S := fun j : Label => 2 * signal G w j.1 (Tilt.four u v p q j) (a j) (b j) -
      (a j ^ 2 + b j ^ 2)
    31 / 16 * S (true, true) + 1 / 16 * S (true, false) +
      β * (S (false, true) + S (false, false)) ≤ 2 + 8 * δ := by
  intro S
  choose x y r h hr hx hy using fun j => normal (a j) (b j)
  let T := fun j : Label => (pulse j.1 (x j) (y j) : Op (Space H))
  have ab (j : Label) (n : E) : Function.Commute (lift (lift (G n))) (T j) := by
    unfold T pulse
    split
    · exact Spin.commute _ _ _
    exact lift_commute (Spin.commute _ _ _)
  have bc (i j : Label) (ne : i.1 ≠ j.1) : Function.Commute (T i) (T j) := by
    unfold T pulse
    by_cases e : i.1 = true
    · rw [ite_eq_left e, ite_eq_right (fun t => ne (e.trans t.symm))]
      exact (Spin.commute _ _ _).symm
    have f : j.1 = true := by simp_all
    rw [ite_eq_right e, ite_eq_left f]
    exact Spin.commute _ _ _
  let s : Strategy E (Space H) (Prod.fst : Label → Bool) :=
    ⟨up (up G), T, w, hw, up_clifford (up_clifford g), fun j => pulse_ok j.1 (h j), ab, bc⟩
  let t := s.table (Tilt.four u v p q)
  have fit := pass t ⟨Space H, inferInstance, inferInstance, s, rfl⟩
  have le (j : Label) : S j ≤ t j ^ 2 :=
    sub_le_iff_le_add'.mpr (response G w j.1 _ _ _ _ _ _ (hr j) (hx j) (hy j))
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le _) (by norm_num : (0:ℝ) ≤ 31 / 16))
    (mul_le_mul_of_nonneg_left (le _) (by norm_num : (0:ℝ) ≤ 1 / 16)))
    (mul_le_mul_of_nonneg_left (add_le_add (le _) (le _)) hb.le)).trans
      (soft_limit unit hb hb' hd frame (s.abs_entry unit) fit)

lemma trial [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1)
    (pass : PassAt u v p q δ) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (g : Rank.Clifford G) (w : Space H)
    (a b c d l m r s : ℝ) :
    31 / 16 * signal G w true u a l + 1 / 16 * signal G w true v b m +
      β * (signal G w false p c r + signal G w false q d s) ≤
      (1 + 4 * δ + (31 / 16 * (a ^ 2 + l ^ 2) + 1 / 16 * (b ^ 2 + m ^ 2) +
        β * (c ^ 2 + r ^ 2 + d ^ 2 + s ^ 2)) / 2) * ⟪w, w⟫ := by
  by_cases h : w = 0
  · simp [h, signal]
  have hw : ⟪‖w‖⁻¹ • w, ‖w‖⁻¹ • w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_pow]
  have t := trial_unit unit pass hd hb hb' fr g _ hw (Tilt.four a b c d) (Tilt.four l m r s)
  have e (i : Bool) (n : E) (z x : ℝ) :
      signal G (‖w‖⁻¹ • w) i n z x = (‖w‖ ^ 2)⁻¹ * signal G w i n z x := by
    rw [signal, signal, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, inv_pow]
  simp only [Tilt.four, ite_true, Bool.false_eq_true, ite_false, e] at t
  rw [real_inner_self_eq_norm_sq]
  have h0 := norm_ne_zero_iff.mpr h
  field_simp at t
  linarith only [t]

set_option maxHeartbeats 1000000 in
-- Expanding four bilinear forms produces a large polynomial identity.
/-- Collect the four bilinear forms and the two quadratic tilt costs. -/
lemma collect [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪Tilt.four u v p q j, Tilt.four u v p q j⟫ = 1)
    (pass : PassAt u v p q δ) (hd : 0 ≤ δ) (hb : 0 < β) (hb' : β ≤ 1)
    (fr : ∀ x, energy₁ u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    (g : Rank.Clifford G) (a b c d l m r s : ℝ)
    (top : 31 / 16 * a ^ 2 + 1 / 16 * b ^ 2 + β * (c ^ 2 + d ^ 2) = 2)
    (cost : 31 / 16 * l ^ 2 + 1 / 16 * m ^ 2 = 2) :
    let L := frame₁ u v a b
    let R := β • col p q c d
    SoftBound (G (L + R)) (G (L - R)) (G (frame₁ u v l m)) (G (β • col p q r s))
      (β * (r ^ 2 + s ^ 2) / 2) δ := by
  intro L R w x z y t h
  have f := trial unit pass hd hb hb' fr g (pair (pair w x) (pair z y))
    a b c d (t * l) (t * m) (h * r) (h * s)
  rw [left_signal g, left_signal g, right_signal g, right_signal g,
    dot, fst, snd, dot, dot, fst, snd, fst, snd] at f
  simp only [Form, L, R, col, frame₁, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left, inner_sub_left,
    real_inner_smul_left, inner_add_right, real_inner_smul_right]
  let N := ⟪w, w⟫ + ⟪x, x⟫ + ⟪z, z⟫ + ⟪y, y⟫
  have htop := congrArg (fun a => a * N) top
  have hcost := congrArg (fun a => a * t ^ 2 * N) cost
  unfold N at htop hcost
  linarith only [htop, hcost, f]

end CHSH.Quantum.Bias
