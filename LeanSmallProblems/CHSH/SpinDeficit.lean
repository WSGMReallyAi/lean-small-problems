module

public import LeanSmallProblems.CHSH.SpinModulus

/-! # Controlling projection deficits instead of moving entries individually -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Coherent
open Spin Error

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {η L b : ℝ}

/-- Young's inequality applied to the residual perpendicular to the old axis. -/
lemma defect {x y w : H} (hx : ⟪x, x⟫ = 1) (hy : ⟪y, y⟫ = 1) (hw : ⟪w, w⟫ ≤ 1)
    (close : ‖x - y‖ ≤ η) (hb : 0 < b) (hb' : b ≤ 1) :
    1 - ⟪y, w⟫ ^ 2 ≤ (1 + b / 4) * (1 - ⟪x, w⟫ ^ 2) + 5 * η ^ 2 / b := by
  let t := ⟪x, w⟫
  let z := w - t • x
  let d := x - y
  have len : ⟪d, d⟫ ≤ η ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) close 2
  have orth : ⟪d, x⟫ = ⟪d, d⟫ / 2 := by
    simp only [d, inner_sub_left, inner_sub_right, hx, hy, real_inner_comm x y]
    ring
  have rz : ⟪z, z⟫ ≤ 1 - t ^ 2 := by
    simp only [z, t, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hx, real_inner_comm x w]
    linarith
  have sq : t ^ 2 ≤ 1 := by
    linarith only [rz, show 0 ≤ ⟪z, z⟫ from real_inner_self_nonneg]
  have dt : ⟪d, z⟫ = t - ⟪y, w⟫ - t * (⟪d, d⟫ / 2) := by
    unfold z
    rw [inner_sub_right, real_inner_smul_right, orth]
    rw [show ⟪d, w⟫ = t - ⟪y, w⟫ by unfold d; rw [inner_sub_left]]
  have h := show 0 ≤ ⟪(b / 2) • z - (2 * t) • d, (b / 2) • z - (2 * t) • d⟫ from
    real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm d z, dt] at h
  have cap : t ^ 2 * ⟪d, d⟫ ≤ η ^ 2 :=
    (mul_le_of_le_one_left real_inner_self_nonneg sq).trans len
  rw [← sub_le_iff_le_add', le_div_iff₀ hb]
  change (1 - ⟪y, w⟫ ^ 2 - (1 + b / 4) * (1 - t ^ 2)) * b ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left rz (sq_nonneg b), cap,
    (mul_le_of_le_one_left (mul_nonneg (sq_nonneg t) real_inner_self_nonneg) hb').trans cap,
    mul_nonneg hb.le (sq_nonneg (t - ⟪y, w⟫))]

lemma move_defect {J I : Type*} {o : J → I} (s : Strategy E H o)
    (x y : J → E) (j : J) (hx : ⟪x j, x j⟫ = 1) (hy : ⟪y j, y j⟫ = 1)
    (close : ‖x j - y j‖ ≤ η) (hb : 0 < b) (hb' : b ≤ 1) :
    1 - s.table y j ^ 2 ≤ (1 + b / 4) * (1 - s.table x j ^ 2) + 5 * η ^ 2 / b := by
  apply defect (w := s.B j s.w) (x := s.A (x j) s.w) (y := s.A (y j) s.w)
    _ _ (((s.hb j).bound _).trans_eq s.unit) _ hb hb'
  · rw [s.ha.data.diag, hx, s.unit, one_mul]
  · rw [s.ha.data.diag, hy, s.unit, one_mul]
  rw [← LinearMap.sub_apply, ← map_sub]
  have eq : ‖s.A (x j - y j) s.w‖ = ‖x j - y j‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, s.ha.data.diag, s.unit, mul_one,
      real_inner_self_eq_norm_sq]
  rwa [eq]

lemma combine {t y z : ℝ} (ht : t ^ 2 ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (first : 1 - z ^ 2 ≤ (1 + b / 4) * (1 - t ^ 2) + 5 * η ^ 2 / b)
    (second : 1 - y ^ 2 ≤ (1 + b / 4) * (1 - z ^ 2) + 5 * η ^ 2 / b) :
    (1 - b) * (1 - y ^ 2) ≤ (1 - b / 2) * (1 - t ^ 2) + 10 * η ^ 2 / b := by
  let a := 1 + b / 4
  let c := 5 * η ^ 2 / b
  have h : (1 - b) * (1 - y ^ 2) ≤ (1 - b) * (a * (a * (1 - t ^ 2) + c) + c) :=
    mul_le_mul_of_nonneg_left (second.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left first (by positivity)) _))
        (sub_nonneg.mpr hb')
  have aa : (1 - b) * a ^ 2 ≤ 1 - b / 2 := by
    unfold a
    nlinarith [sq_nonneg b, pow_pos hb 3]
  have cc : (1 - b) * (a + 1) ≤ 2 := by unfold a; nlinarith
  have e := mul_le_mul_of_nonneg_right cc (show 0 ≤ c by unfold c; positivity)
  have eq : 10 * η ^ 2 / b = 2 * c := by unfold c; ring
  rw [eq]
  linarith only [h, e, mul_le_mul_of_nonneg_right aa (sub_nonneg.mpr ht)]

lemma truncate {t y a : ℝ} (ha : 1 - L ^ 2 ≤ a ^ 2) (hl : 0 ≤ L) (hl' : L ≤ 1 / 4)
    (ht : t ^ 2 ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (eq : b * L = 3 * η)
    (bound : (1 - b) * (1 - y ^ 2) ≤ (1 - b / 2) * (1 - t ^ 2) + 10 * η ^ 2 / b) :
    cut (8 * η * L) t ^ 2 ≤ (1 - b) * y ^ 2 + b * a ^ 2 := by
  have pos : 0 ≤ η := by nlinarith
  have ke : 10 * η ^ 2 / b = 10 / 3 * η * L := by
    rw [div_eq_iff hb.ne']
    linarith only [congrArg (fun x => η * x) eq]
  rw [ke] at bound
  have av := mul_le_mul_of_nonneg_left ha hb.le
  have k : b * L ^ 2 = 3 * η * L := by linarith only [congrArg (fun x => x * L) eq]
  unfold cut
  rcases le_total |t| (8 * η * L) with h | h
  · rw [max_eq_right (by linarith), zero_pow (by decide)]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  rw [max_eq_left (by linarith)]
  have saving : (|t| - 8 * η * L) ^ 2 ≤ t ^ 2 - 8 * η * L * |t| := by
    linarith only [sq_abs t, mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * η * L by positivity)]
  by_cases large : 4 / 5 ≤ |t|
  · linarith only [saving, bound, av, k, mul_nonneg hb.le (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left large (show 0 ≤ η * L by positivity), show 0 ≤ η * L by positivity]
  have margin : 19 / 9 * L ^ 2 ≤ (1 - t ^ 2) / 2 := by
    nlinarith [sq_abs t, abs_nonneg t, pow_le_pow_left₀ (abs_nonneg t) (le_of_not_ge large) 2,
      pow_le_pow_left₀ hl hl' 2]
  linarith only [saving, bound, av, k, mul_le_mul_of_nonneg_left margin hb.le,
    show 0 ≤ η * L * |t| by positivity]

end CHSH.Quantum.Coherent
