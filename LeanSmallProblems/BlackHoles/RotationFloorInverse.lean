module
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

/-! # Prescribing successive mass gaps
The analysis in notes/rotation-cone.md supplies the transfer functions.
These estimates do not assume any quantitative lower bound for the slope
of the entire prefix.
-/
@[expose] public section
noncomputable section
namespace RotationFloorInverse
open Real Set

/-- Plateau half-angle π/3, drop width 1/500 and square-root ratio 1/5. -/
theorem initialWindow {y : ℝ} (lo : 1 / 5 ≤ y) (hi : y ≤ 201 / 1000) :
    47 / 50 ≤ (y + √(3 * (1 - y ^ 2))) / 2 ∧
    (y + √(3 * (1 - y ^ 2))) / 2 ≤ 19 / 20 := by
  have a : 168 / 100 ≤ √(3 * (1 - y ^ 2)) :=
    le_sqrt_of_sq_le (by nlinarith)
  have b : √(3 * (1 - y ^ 2)) ≤ 1698 / 1000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  constructor <;> linarith

theorem angleLoss {y z : ℝ} (h : 1 / 5 ≤ y) (lo : 0 ≤ z)
    (hi : z ≤ 191 / 1000) (u : y ≤ 201 / 1000) :
    9 / 1000 ≤ arcsin y - arcsin z := by
  have a := abs_sin_sub_sin_le (arcsin y) (arcsin z)
  rw [sin_arcsin (by linarith : -1 ≤ y) (by linarith),
    sin_arcsin (by linarith : -1 ≤ z) (by linarith),
    abs_of_nonneg (sub_nonneg.mpr (arcsin_le_arcsin (by linarith : z ≤ y)))] at a
  linarith [(abs_le.mp a).2]

theorem angleReserve {a b : ℝ} (hb : 0 ≤ b) (ha : a ≤ π / 2)
    (space : 9 / 1000 ≤ a - b) (large : 47 / 50 ≤ sin a) :
    1 - sin a ≤ 20 * (sin a - sin b) := by
  have lt : b < a := by linarith
  have ca := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π / 2)) (π / 2)
    from ⟨by linarith [pi_pos],ha⟩)
  have k : 1 - sin a ≤ 9 / 50 * cos a := by
    nlinarith [sin_sq_add_cos_sq a, sin_le_one a,
      mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr (sin_le_one a))]
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope sin cos lt continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  have low : cos a ≤ cos x := antitoneOn_cos
    ⟨hb.trans hx.1.le,by linarith [hx.2,pi_pos]⟩
    ⟨hb.trans lt.le,by linarith [pi_pos]⟩ hx.2.le
  rw [eq,le_div_iff₀ (sub_pos.mpr lt)] at low
  nlinarith [mul_le_mul_of_nonneg_left space ca]

/-- Transfer of a relative gap through the already fixed prefix. -/
theorem throughPrefix {G : ℝ → ℝ} (inc : MonotoneOn G (Icc 0 1))
    (conc : ConcaveOn ℝ (Icc 0 1) G) {x z : ℝ} (hx : x ≤ 1)
    (hz : 0 ≤ z) (step : 1 - x ≤ 20 * (x - z)) :
    G 1 - G x ≤ 20 * (G x - G z) := by
  have h : z ∈ Icc (0 : ℝ) 1 := ⟨hz,by linarith⟩
  have a := conc.2 (right_mem_Icc.mpr zero_le_one) h
    (show (0 : ℝ) ≤ 1 / 21 by norm_num) (show (0 : ℝ) ≤ 20 / 21 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at a
  have b := inc (show 1/21 * 1 + 20/21 * z ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith,by linarith⟩) (show x ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith,hx⟩) (by linarith)
  linarith

theorem selectExact {G : ℝ → ℝ} {a b target old prev : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn G (Icc a b)) (right : G b = old)
    (room : prev - old ≤ 20 * (old - G a))
    (request : 20 * (old - target) ≤ prev - old) (lt : target < old) :
    ∃ x ∈ Icc a b, G x = target :=
  intermediate_value_Icc ab cont (show target ∈ Icc (G a) (G b)
    from ⟨by linarith,by linarith⟩)

/-- One coherent infinite chain of prefix choices. -/
theorem compatible {P : Type} (Good : ℕ → P → Prop) (Extends : P → P → Prop)
    (start : P) (hs : Good 0 start)
    (step : ∀ n p, Good n p → ∃ q, Good (n + 1) q ∧ Extends p q) :
    ∃ chain : ℕ → P, chain 0 = start ∧ ∀ n, Good n (chain n) ∧
      Extends (chain n) (chain (n + 1)) := by
  classical
  let next (n : ℕ) (p : {x // Good n x}) : {x // Good (n + 1) x} :=
    ⟨(step n p.val p.property).choose,(step n p.val p.property).choose_spec.1⟩
  let state : (n : ℕ) → {x // Good n x} := Nat.rec ⟨start,hs⟩ next
  exact ⟨fun n => (state n).val,rfl,fun n =>
    ⟨(state n).property,(step n (state n).val (state n).property).choose_spec.2⟩⟩

end RotationFloorInverse
