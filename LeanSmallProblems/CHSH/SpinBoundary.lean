module

public import LeanSmallProblems.CHSH.Plane

/-! # An exposed boundary of spin correlations in arbitrary dimension -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A D B C U X T : Op H} {a b r q : ℝ} {w : H}

structure Pair (A D B C : Op H) (r : ℝ) : Prop where
  ha : Observable A
  hd : Observable D
  hb : Observable B
  hc : Observable C
  ab : Function.Commute A B
  ac : Function.Commute A C
  db : Function.Commute D B
  dc : Function.Commute D C
  bc : Function.Commute B C
  spin : ∀ v, A (D v) + D (A v) = (2 * r) • v

lemma Pair.cross (h : Pair A D B C r) (w : H) :
    ⟪A (B w), D (C w)⟫ = r * ⟪B w, C w⟫ := by
  have k := congrArg (fun v => ⟪B w, v⟫) (h.spin (C w))
  simp only [inner_add_right, real_inner_smul_right, ← h.ha.symm (B w) (D (C w)),
    ← h.hd.symm (B w) (A (C w))] at k
  have e : ⟪D (B w), A (C w)⟫ = ⟪A (B w), D (C w)⟫ := by
    rw [h.db w, h.ac w, h.ab w, h.dc w, h.hb.symm, h.bc (A w), ← h.hc.symm,
      real_inner_comm]
  linarith

/-- The weights already include the normalisation by the support value. -/
theorem support (h : Pair A D B C r) (hw : ⟪w, w⟫ = 1)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (unit : a ^ 2 + b ^ 2 + 2 * a * b * r = 1) :
    a * ⟪A w, B w⟫ + b * ⟪D w, C w⟫ ≤ 1 ∧
    (a * ⟪A w, B w⟫ + b * ⟪D w, C w⟫ = 1 →
      a • A (B w) + b • D (C w) = w ∧ (0 < r → B w = C w)) := by
  let v := a • A (B w) + b • D (C w)
  have hs : ⟪w, v⟫ = a * ⟪A w, B w⟫ + b * ⟪D w, C w⟫ := by
    simp only [v, inner_add_right, real_inner_smul_right, h.ha.symm, h.hd.symm]
  have l := (h.hb.bound w).trans_eq hw
  have k := (h.hc.bound w).trans_eq hw
  have cross : ⟪B w, C w⟫ ≤ 1 := by
    have e := real_inner_self_nonneg (x := B w - C w)
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (B w) (C w)] at e
    linarith
  have ev : ⟪v, v⟫ ≤ a ^ 2 + b ^ 2 + 2 * a * b * r * ⟪B w, C w⟫ := by
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (A (B w)) (D (C w)), h.cross]
    linarith only [mul_le_mul_of_nonneg_left ((h.ha.bound _).trans l) (sq_nonneg a),
      mul_le_mul_of_nonneg_left ((h.hd.bound _).trans k) (sq_nonneg b)]
  have h₁ : ⟪v, v⟫ ≤ 1 := by
    linarith only [ev, unit, mul_le_mul_of_nonneg_left cross
      (show 0 ≤ 2 * a * b * r by positivity)]
  have err : ⟪v - w, v - w⟫ = ⟪v, v⟫ - 2 * ⟪w, v⟫ + 1 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm w v, hw]
    ring
  have nn := real_inner_self_nonneg (x := v - w)
  refine ⟨by linarith only [hs, h₁, err, nn], fun hit => ?_⟩
  have hv : v = w := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (by linarith only [hs, h₁, err, hit, nn]))
  refine ⟨hv, fun pos => ?_⟩
  rw [hv, hw] at ev
  have e : 1 ≤ ⟪B w, C w⟫ := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * a * b * r by positivity)
    linarith only [unit, ev]
  have g := real_inner_self_nonneg (x := B w - C w)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply le_antisymm _ g
  simp only [inner_sub_left, inner_sub_right, real_inner_comm (B w) (C w)]
  linarith only [l, k, e]

lemma locked (hw : ⟪w, w⟫ = 1) (hu : Observable U) (huu : ∀ v, U (U v) = v)
    (hb : Observable B) (ht : Observable T) (ub : Function.Commute U B)
    (ut : Function.Commute U T) (xb : Function.Commute X B) (tb : Function.Commute T B)
    (spin : ∀ v, U (X v) + X (U v) = (2 * q) • v) (same : B w = U w) :
    ⟪X w, T w⟫ = q * ⟪U w, T w⟫ ∧ ⟪X w, T w⟫ ^ 2 ≤ q ^ 2 := by
  have inv : B (B w) = w := by rw [same, ← ub w, same, huu]
  have id : ⟪X (U w), U (T w)⟫ = ⟪X w, T w⟫ := by
    rw [ut w, ← same, xb w, hb.symm, ← tb (B w), inv]
  have e := congrArg (fun v => ⟪v, U (T w)⟫) (spin w)
  simp only [inner_add_left, real_inner_smul_left, hu.symm (X w) (U (T w)), huu, id,
    ← hu.symm w (T w)] at e
  have hx : ⟪X w, T w⟫ = q * ⟪U w, T w⟫ := by linarith
  refine ⟨hx, ?_⟩
  rw [hx, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((Plane.bound _ _ ((ht.bound w).trans_eq hw)).trans ((hu.bound w).trans_eq hw))

theorem boundary (h : Pair A D B C r) (hw : ⟪w, w⟫ = 1)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (unit : a ^ 2 + b ^ 2 + 2 * a * b * r = 1)
    (hit : a * ⟪A w, B w⟫ + b * ⟪D w, C w⟫ = 1)
    (hu : Observable U) (huu : ∀ v, U (U v) = v)
    (defU : ∀ y, U y = a • A y + b • D y)
    (ht : Observable T) (ut : Function.Commute U T)
    (xb : Function.Commute X B) (xc : Function.Commute X C)
    (other : Function.Commute T B ∨ Function.Commute T C)
    (spin : ∀ v, U (X v) + X (U v) = (2 * q) • v) :
    ⟪X w, T w⟫ = q * ⟪U w, T w⟫ ∧ ⟪X w, T w⟫ ^ 2 ≤ q ^ 2 := by
  obtain ⟨e, f⟩ := (support h hw ha hb hr.le unit).2 hit
  have eq := f hr
  have same : B w = U w := by
    have k : U (B w) = w := by
      rw [← eq] at e
      rw [defU]
      exact e
    exact (huu (B w)).symm.trans (congrArg U k)
  rcases other with g | g
  · have ub : Function.Commute U B := by
      intro y; rw [defU, defU, map_add, map_smul, map_smul, h.ab y, h.db y]
    exact locked hw hu huu h.hb ht ub ut xb g spin same
  · have uc : Function.Commute U C := by
      intro y; rw [defU, defU, map_add, map_smul, map_smul, h.ac y, h.dc y]
    exact locked hw hu huu h.hc ht uc ut xc g spin (eq.symm.trans same)

theorem orthogonal (h : Pair A D B C 0) (hw : ⟪w, w⟫ = 1)
    (ha : 0 < a) (hb : 0 < b) (unit : a ^ 2 + b ^ 2 = 1)
    (hit : a * ⟪A w, B w⟫ + b * ⟪D w, C w⟫ = 1)
    (p : Pair A X B T 0) (s : Pair D X C T 0) : ⟪X w, T w⟫ = 0 := by
  have e := ((support h hw ha hb le_rfl (by simpa using unit)).2 hit).1
  rw [p.hd.symm]
  conv => lhs; lhs; rw [← e]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, p.cross, s.cross]
  ring

/-- Positive Gram determinant gives strict room to improve the third
correlation when only the first of the two anchor labels is retained. -/
theorem gram_gap {u v c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hc' : 2 * c ^ 2 = 1 + r) (hs' : 2 * s ^ 2 = 1 - r)
    (hg : 0 < 1 + 2 * r * u * v - r ^ 2 - u ^ 2 - v ^ 2) :
    |(u + v) / (2 * c)| < c * |u| + s * √(1 - u ^ 2) := by
  have k : (v - r * u) ^ 2 < (1 - r ^ 2) * (1 - u ^ 2) := by linarith
  have e : (2 * c * s) ^ 2 = 1 - r ^ 2 := by
    linear_combination (2 * s ^ 2) * hc' + (1 + r) * hs'
  have hr : 0 < 1 - r ^ 2 := e ▸ (by positivity : 0 < (2 * c * s) ^ 2)
  have hu : 0 < 1 - u ^ 2 := pos_of_mul_pos_right ((sq_nonneg _).trans_lt k) hr.le
  have aux : |v - r * u| < 2 * c * s * √(1 - u ^ 2) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hu.le, e]
    exact k
  rw [abs_div, abs_of_pos (show 0 < 2 * c by positivity), div_lt_iff₀ (by positivity)]
  have eq : u + v = 2 * c ^ 2 * u + (v - r * u) := by rw [hc']; ring
  rw [eq]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * c ^ 2 by positivity)]
  linarith

end CHSH.Quantum.Spin
