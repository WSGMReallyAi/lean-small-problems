module
public import LeanSmallProblems.BlackHoles.RotationVectorBridge

/-! # Kerr string parameters from the physical horizon rod, charge and spin -/
@[expose] public section
noncomputable section
namespace RotationSeedCubic

def poly (h q J z : ℝ) :=
  z ^ 3 - h ^ 2 * z ^ 2 - (4 * q ^ 2 * h ^ 2 + 16 * J ^ 2) * z - 64 * J ^ 2 * q ^ 2

theorem rod_iff (h q J z : ℝ) (hz : 0 < z) :
    poly h q J z = 0 ↔ z ^ 2 / (z + 4 * q ^ 2) - 16 * J ^ 2 / z = h ^ 2 := by
  have hp : 0 < z + 4 * q ^ 2 := by positivity
  unfold poly
  field_simp
  constructor <;> intro H <;> linarith only [H]

theorem monotone (q J x y : ℝ) (hx : 0 < x) (hlt : x < y) :
    x ^ 2 / (x + 4 * q ^ 2) - 16 * J ^ 2 / x <
    y ^ 2 / (y + 4 * q ^ 2) - 16 * J ^ 2 / y := by
  have hy := hx.trans hlt
  have h₁ : 16 * J ^ 2 / y ≤ 16 * J ^ 2 / x :=
    div_le_div_of_nonneg_left (by positivity) hx hlt.le
  have h₂ : x ^ 2 / (x + 4 * q ^ 2) < y ^ 2 / (y + 4 * q ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < y - x := sub_pos.mpr hlt
    linarith only [show 0 < (y - x) * (x * y + 4 * q ^ 2 * (x + y)) by positivity]
  linarith only [h₁, h₂]

theorem uniquePositive {h : ℝ} (hh : 0 < h) (q J : ℝ) :
    ∃! z : ℝ, 0 < z ∧ poly h q J z = 0 := by
  let a := h ^ 2
  let b := 4 * q ^ 2 * h ^ 2 + 16 * J ^ 2
  let c := 64 * J ^ 2 * q ^ 2
  let R := a + b + c + 1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 1 ≤ R := by unfold R; linarith
  have hra : a ≤ R := by unfold R; linarith
  have h₁ : poly h q J a ≤ 0 := by
    change a ^ 3 - a * a ^ 2 - b * a - c ≤ 0
    linarith only [mul_nonneg hb ha.le, hc]
  have h₂ : 0 ≤ poly h q J R := by
    change 0 ≤ R ^ 3 - a * R ^ 2 - b * R - c
    have hr' : R ≤ R ^ 2 := by nlinarith
    have hp := mul_nonneg hb (sub_nonneg.mpr hr')
    have hq := mul_nonneg hc (sub_nonneg.mpr (hr.trans hr'))
    have hd : R ^ 3 = (a + b + c + 1) * R ^ 2 := by unfold R; ring
    linarith only [hp, hq, hd, sq_nonneg R]
  obtain ⟨z, hz, h₀⟩ := intermediate_value_Icc hra
    (show ContinuousOn (poly h q J) _ by unfold poly; fun_prop) ⟨h₁, h₂⟩
  have pz := ha.trans_le hz.1
  refine ⟨z, ⟨pz, h₀⟩, ?_⟩
  rintro y ⟨py, ey⟩
  have ez := (rod_iff h q J z pz).mp h₀
  have eq := (rod_iff h q J y py).mp ey
  rcases lt_trichotomy y z with lt | eq' | gt
  · linarith only [ez, eq, monotone q J y z py lt]
  · exact eq'
  · linarith only [ez, eq, monotone q J z y pz gt]

theorem recover {h q J z : ℝ} (hz : 0 < z) (hp : poly h q J z = 0) :
    let m := z / Real.sqrt (z + 4 * q ^ 2)
    let a := 2 * J / Real.sqrt z
    let sh := 2 * q / Real.sqrt z
    let ch := Real.sqrt (z + 4 * q ^ 2) / Real.sqrt z
    0 < m ∧ 0 < ch ∧ ch ^ 2 - sh ^ 2 = 1 ∧ m * sh * ch / 2 = q ∧
      m * a * ch / 2 = J ∧ m ^ 2 - 4 * a ^ 2 = h ^ 2 := by
  have hx : 0 < z + 4 * q ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hz
  have ht := Real.sqrt_pos.mpr hx
  dsimp
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hx.le]
    field_simp
    ring
  · field_simp
    rw [Real.sq_sqrt hz.le]
    ring
  · field_simp
    rw [Real.sq_sqrt hz.le]
    ring
  · rw [div_pow, div_pow, Real.sq_sqrt hz.le, Real.sq_sqrt hx.le,
      ← (rod_iff h q J z hz).mp hp]
    ring

end RotationSeedCubic
