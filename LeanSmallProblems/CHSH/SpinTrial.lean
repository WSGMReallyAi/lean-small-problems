module

public import LeanSmallProblems.CHSH.SpinTilt

/-! # Testing a four-axis family with two independent receiver qubits -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open CHSH.Quantum.Spin CHSH.Quantum.Contact OnePoint
namespace CHSH.Quantum.Tilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def four (u v p q : E) (j : Label) :=
  if j.1 then (if j.2 then u else v) else (if j.2 then p else q)

def Pass (u v p q : E) : Prop :=
  ∀ t, Spin.Feasible.{0} Prod.fst (four u v p q) t → Single Prod.fst (four u v p q) t

theorem limit {u v p q : E} {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (frame : ∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    {t : Label → ℝ} (fit : Cap.Fits Prod.fst (four u v p q) (fun j => t j ^ 2)) :
    t (true, true) ^ 2 + t (true, false) ^ 2 +
      β * (t (false, true) ^ 2 + t (false, false) ^ 2) ≤ 2 := by
  obtain ⟨k, x, hx, h⟩ := fit
  have f := frame x
  unfold energy at f
  have g := add_le_add le_rfl (mul_le_of_le_one_left (Cap.flag_pos k false) hb') |>.trans
    (flag_limit k)
  have e := mul_le_mul_of_nonneg_right g (show 0 ≤ 1 - ‖x‖ ^ 2 by nlinarith [norm_nonneg x])
  have l (i : Bool) : t (true, i) ^ 2 ≤
      ⟪if i then u else v, x⟫ ^ 2 + Cap.flag k true * (1 - ‖x‖ ^ 2) := h (true, i)
  have r (i : Bool) : β * t (false, i) ^ 2 ≤
      β * (⟪if i then p else q, x⟫ ^ 2 + Cap.flag k false * (1 - ‖x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (h (false, i)) hb.le
  have a := add_le_add (add_le_add (l true) (l false)) (add_le_add (r true) (r false))
  simp only [ite_true, Bool.false_eq_true, ite_false] at a
  linarith only [a, f, e]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Space (H : Type) := D (D H)

def pulse (i : Bool) (a b : ℝ) : Op (Space H) :=
  if i then pauli a b else lift (pauli a b)

lemma pulse_ok (i : Bool) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    Observable (pulse i a b : Op (Space H)) := by
  unfold pulse
  split
  · exact pauli_obs h
  · exact lift_obs (pauli_obs h)

lemma normal (a b : ℝ) :
    ∃ x y r : ℝ, x ^ 2 + y ^ 2 = 1 ∧ r ^ 2 = a ^ 2 + b ^ 2 ∧ r * x = a ∧ r * y = b := by
  by_cases h : 0 < a ^ 2 + b ^ 2
  · let r := √(a ^ 2 + b ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have e : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt h.le
    exact ⟨a/r, b/r, r, by rw [div_pow, div_pow, ← add_div, e, div_self h.ne'], e,
      by field_simp, by field_simp⟩
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  exact ⟨1, 0, 0, by norm_num, by simp [ha, hb], by simp [ha], by simp [hb]⟩

def signal (G : E →ₗ[ℝ] Op H) (w : Space H) (i : Bool) (n : E) (a b : ℝ) :=
  ⟪lift (lift (G n)) w, pulse i a b w⟫

lemma response (G : E →ₗ[ℝ] Op H) (w : Space H) (i : Bool) (n : E)
    (a b x y r : ℝ) (hr : r ^ 2 = a ^ 2 + b ^ 2) (hx : r * x = a) (hy : r * y = b) :
    2 * signal G w i n a b ≤ a ^ 2 + b ^ 2 + signal G w i n x y ^ 2 := by
  have e (v : D H) : r • pauli x y v = pauli a b v := by
    apply extD <;> simp [pauli_apply, smul_add, smul_sub, smul_smul, hx, hy]
  have g : r • pulse i x y w = pulse i a b w := by
    unfold pulse
    split
    · apply extD <;> simp [pauli_apply, smul_add, smul_sub, smul_smul, hx, hy]
    exact extD (e w.fst) (e w.snd)
  have f : r * signal G w i n x y = signal G w i n a b := by
    unfold signal
    rw [← real_inner_smul_right, g]
  nlinarith only [hr, f, sq_nonneg (r - signal G w i n x y)]

variable {u v p q : E} {β : ℝ}

lemma trial_unit [FiniteDimensional ℝ E]
    (unit : ∀ j, ⟪four u v p q j, four u v p q j⟫ = 1)
    (pass : Pass u v p q) (hb : 0 < β) (hb' : β ≤ 1)
    (frame : ∀ x, energy u v x + β * energy p q x ≤ ‖x‖ ^ 2)
    {G : E →ₗ[ℝ] Op H} (g : Rank.Clifford G) (w : Space H) (hw : ⟪w, w⟫ = 1)
    (a b : Label → ℝ) :
    let S := fun j : Label => 2 * signal G w j.1 (four u v p q j) (a j) (b j) -
      (a j ^ 2 + b j ^ 2)
    S (true, true) + S (true, false) + β * (S (false, true) + S (false, false)) ≤ 2 := by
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
  let t := s.table (four u v p q)
  have fit := (single_iff unit).mp (pass t ⟨Space H, inferInstance, inferInstance, s, rfl⟩)
  have le (j : Label) : S j ≤ t j ^ 2 :=
    sub_le_iff_le_add'.mpr (response G w j.1 _ _ _ _ _ _ (hr j) (hx j) (hy j))
  exact (add_le_add (add_le_add (le _) (le _))
    (mul_le_mul_of_nonneg_left (add_le_add (le _) (le _)) hb.le)).trans
      (limit hb hb' frame fit)

end CHSH.Quantum.Tilt
