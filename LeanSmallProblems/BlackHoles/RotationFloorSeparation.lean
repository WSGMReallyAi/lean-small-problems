module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! # Exponential separation of two ordered zero-parameter trajectories
Divide the difference of radial speeds D by their sum S.
The scalar distance is the independent variable.
-/
@[expose] public section
noncomputable section
namespace RotationFloorSeparation
open Set Real

theorem logarithmic {u w p q : ℝ} (d : 0 < w - u) (s : 0 < w + u)
    (v : 0 < p + q) (shell : w ^ 2 + q ^ 2 = u ^ 2 + p ^ 2) :
    1 ≤ (p - q) / 2 / (w - u) - (-(p + q) / 2) / (w + u) := by
  have eq : (p - q) * (p + q) = (w - u) * (w + u) := by nlinarith
  have t : (p - q) / 2 / (w - u) = (w + u) / (2 * (p + q)) := by
    field_simp
    linarith
  rw [t]
  field_simp
  nlinarith [sq_nonneg (w + u - (p + q))]

theorem ratio {D S v z : ℝ → ℝ} {e : ℝ} (pe : 0 < e)
    (cd : ContinuousOn D (Icc 0 e)) (cs : ContinuousOn S (Icc 0 e))
    (pd : ∀ x ∈ Icc 0 e, 0 < D x) (ps : ∀ x ∈ Icc 0 e, 0 < S x)
    (dd : ∀ x ∈ Ioo 0 e, HasDerivAt D (v x) x)
    (ds : ∀ x ∈ Ioo 0 e, HasDerivAt S (z x) x)
    (speed : ∀ x ∈ Ioo 0 e, 1 ≤ v x / D x - z x / S x) :
    D 0 / S 0 ≤ D e / S e * exp (-e) := by
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope
    (fun t => log (D t) - log (S t)) (fun t => v t / D t - z t / S t) pe
    ((cd.log (fun t ht => (pd t ht).ne')).sub (cs.log (fun t ht => (ps t ht).ne')))
    (fun t ht => ((dd t ht).log (pd t (Ioo_subset_Icc_self ht)).ne').sub
      ((ds t ht).log (ps t (Ioo_subset_Icc_self ht)).ne'))
  have k := speed x hx
  rw [eq, le_div_iff₀ (by linarith : 0 < e - 0)] at k
  have a := pd 0 (left_mem_Icc.mpr pe.le)
  have b := ps 0 (left_mem_Icc.mpr pe.le)
  have c := pd e (right_mem_Icc.mpr pe.le)
  have d := ps e (right_mem_Icc.mpr pe.le)
  apply (log_le_log_iff (div_pos a b) (mul_pos (div_pos c d) (exp_pos _))).mp
  rw [log_mul (div_pos c d).ne' (exp_pos _).ne', log_exp, log_div a.ne' b.ne',
    log_div c.ne' d.ne']
  linarith

/-- The same initial gap has a height bound and a distance bound. -/
theorem tail {u w p q : ℝ → ℝ} {e C : ℝ} (pe : 0 < e)
    (cw : ContinuousOn w (Icc 0 e)) (cu : ContinuousOn u (Icc 0 e))
    (pos : ∀ x ∈ Icc 0 e, 0 < u x ∧ u x < w x)
    (dw : ∀ x ∈ Ioo 0 e, HasDerivAt w (-q x / 2) x)
    (du : ∀ x ∈ Ioo 0 e, HasDerivAt u (-p x / 2) x)
    (shell : ∀ x ∈ Ioo 0 e, 0 < p x + q x ∧ w x ^ 2 + q x ^ 2 = u x ^ 2 + p x ^ 2)
    (cap : w 0 ≤ C) :
    w 0 - u 0 ≤ w e ∧ w 0 - u 0 ≤ 2 * C * exp (-e) := by
  have d : ∀ x ∈ Ioo 0 e, HasDerivAt (fun y => w y - u y) ((p x - q x) / 2) x := by
    intro x hx
    convert (dw x hx).sub (du x hx) using 1
    ring
  have s : ∀ x ∈ Ioo 0 e, HasDerivAt (fun y => w y + u y) (-(p x + q x) / 2) x := by
    intro x hx
    convert (dw x hx).add (du x hx) using 1
    ring
  have a : ∀ x ∈ Icc 0 e, 0 < w x - u x := fun x h => sub_pos.mpr (pos x h).2
  have b : ∀ x ∈ Icc 0 e, 0 < w x + u x := fun x h => by
    obtain ⟨l,r⟩ := pos x h
    linarith
  have h := ratio (v := fun x => (p x - q x) / 2) (z := fun x => -(p x + q x) / 2)
    pe (cw.sub cu) (cw.add cu) a b d s (fun x hx => logarithmic
      (a x (Ioo_subset_Icc_self hx)) (b x (Ioo_subset_Icc_self hx)) (shell x hx).1 (shell x hx).2)
  have left := left_mem_Icc.mpr pe.le
  have right := right_mem_Icc.mpr pe.le
  have upper := (pos e right).1
  constructor
  · obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope (fun y => w y - u y)
      (fun x => (p x - q x) / 2) pe (cw.sub cu) d
    have m := Ioo_subset_Icc_self hx
    have t : 0 < p x - q x := by
      apply pos_of_mul_pos_left _ (shell x hx).1.le
      nlinarith only [(shell x hx).2, mul_pos (a x m) (b x m)]
    have z := (div_pos t (by norm_num : (0 : ℝ) < 2))
    rw [eq] at z
    rw [lt_div_iff₀ (by linarith : 0 < e - 0)] at z
    linarith
  · have v : (w e - u e) / (w e + u e) ≤ 1 := (div_le_one (b e right)).mpr (by linarith)
    have f := h.trans (mul_le_mul_of_nonneg_right v (exp_pos _).le)
    simp only [Pi.add_apply, Pi.sub_apply] at f
    rw [div_le_iff₀ (b 0 left)] at f
    nlinarith only [f, mul_le_mul_of_nonneg_right
      (show w 0 + u 0 ≤ 2 * C by linarith [(pos 0 left).2]) (exp_pos (-e)).le]

end RotationFloorSeparation
