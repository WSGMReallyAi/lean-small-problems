module
public import LeanSmallProblems.BlackHoles.RotationFlowComparison
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The rescaled area radius along a static orbit -/
@[expose] public section
noncomputable section
namespace RotationMassArea
open Set Filter Topology

theorem radial {X t : ℝ → ℝ} {y w : ℝ}
    (hx : HasDerivAt X (t y) y) (ht : HasDerivAt t (-w / 2) y) :
    HasDerivAt (fun z => Real.exp (X z / 2)) (Real.exp (X y / 2) * t y / 2) y ∧
    HasDerivAt (fun z => Real.exp (X z / 2) * t z / 2)
      ((t y ^ 2 - w) * Real.exp (X y / 2) / 4) y := by
  have hd := (hx.div_const 2).exp
  constructor
  · convert hd using 1
    ring
  convert (hd.mul ht).div_const 2 using 1
  ring

theorem radius {t s h w r : ℝ} (he : t ^ 2 + s = h ^ 2 + w) :
    (t ^ 2 - w) * r / 4 = (h ^ 2 - s) * r / 4 ∧
    (r * t / 2) ^ 2 - (h * r / 2) ^ 2 = r ^ 2 * w / 4 - r ^ 2 * s / 4 := by
  constructor
  · linear_combination r / 4 * he
  · linear_combination r ^ 2 / 4 * he

variable {R P S : ℝ → ℝ} {h : ℝ}

def first (R P : ℝ → ℝ) (h y : ℝ) := P y ^ 2 - (h * R y / 2) ^ 2
def out (R P : ℝ → ℝ) (h y : ℝ) := Real.exp (-h * y / 2) * (P y + h * R y / 2)

theorem derivatives {y : ℝ} (hr : HasDerivAt R (P y) y)
    (hp : HasDerivAt P ((h ^ 2 - S y) * R y / 4) y) :
    HasDerivAt (first R P h) (-(P y * R y * S y) / 2) y ∧
    HasDerivAt (out R P h)
      (-(Real.exp (-h * y / 2) * R y * S y) / 4) y := by
  constructor
  · convert (hp.pow 2).sub (((hr.const_mul h).div_const 2).pow 2) using 1
    · rfl
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · convert ((((hasDerivAt_id' y).const_mul (-h)).div_const 2).exp).mul
      (hp.add ((hr.const_mul h).div_const 2)) using 1
    · rfl
    simp only [Pi.add_apply]
    ring

theorem squeeze_aux {F G : ℝ → ℝ} {b : ℝ}
    (hf : ∀ y ≥ 0, HasDerivAt F (G y) y) (hg : ∀ y ≥ 0, G y ≤ 0)
    (hl : Tendsto F atTop (𝓝 b)) {y : ℝ} (hy : 0 ≤ y) : b ≤ F y := by
  have hm : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hh : 0 ≤ x := interior_subset hx
    rw [(hf x hh).deriv]
    exact hg x hh
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop y] with z hz
  exact hm hy (hy.trans hz) hz

theorem lower {h p r m : ℝ} (hp : 0 ≤ p) (hf : m ≤ p ^ 2 - (h * r / 2) ^ 2) :
    √m ≤ p := by
  exact Real.sqrt_le_iff.mpr ⟨hp, by linarith [sq_nonneg (h * r / 2)]⟩

theorem mass_area {M d h c x : ℝ} (hh : 0 < h) (hm : 0 < M)
    (hd : h / M ≤ d) (hw : 2 * d = 2 + h * c) :
    0 < Real.exp (x / 2) + h * (Real.exp (x / 2) * (c / 2)) := by
  have hp : 0 < d := (div_pos hh hm).trans_le hd
  convert mul_pos (Real.exp_pos (x / 2)) hp using 1
  linear_combination -Real.exp (x / 2) / 2 * hw

theorem compare {y m : ℝ} (hh : 0 < h) (hy : 0 < R y) (hm : 0 ≤ m)
    (hr : HasDerivAt R (P y) y) (hp : √((h * R y / 2) ^ 2 + m) ≤ P y) :
    0 ≤ deriv (fun t => Real.exp (-h * t / 2) *
      (√((h * R t / 2) ^ 2 + m) + h * R t / 2)) y := by
  have ha := (hr.const_mul h).div_const 2
  have hb : 0 < (h * R y / 2) ^ 2 + m := by positivity
  have hs := (((ha.pow 2).add_const m).sqrt hb.ne')
  have hd := ((((hasDerivAt_id' y).const_mul (-h)).div_const 2).exp).mul (hs.add ha)
  let v := √((h * R y / 2) ^ 2 + m)
  have hv : 0 < v := Real.sqrt_pos.mpr hb
  refine (show 0 ≤ Real.exp (-h * y / 2) * (h / 2) *
      (v + h * R y / 2) * (P y - v) / v from
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp)) hv.le).trans_eq ?_
  refine Eq.trans ?_ hd.deriv.symm
  simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  dsimp only [v] at hv ⊢
  field_simp
  ring

end RotationMassArea
