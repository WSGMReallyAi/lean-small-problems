module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Local charts on the bifurcate horizon and at either pole
The analytic division lemmas are in one variable. Joint analytic
dependence and the geometry of the charts are treated separately in
notes/rotation-spacetime.md. -/
@[expose] public section
noncomputable section
namespace RotationHorizon

/-- A zero of a real analytic function yields an analytic quotient. -/
theorem divide {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) (hz : f a = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ ∀ b, f b = (b - a) * g b := by
  refine ⟨dslope f a, hf.dslope a, fun b => ?_⟩
  simpa only [smul_eq_mul, hz, sub_zero] using (sub_smul_dslope f a b).symm

theorem divide_twice {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0)
    (hd : deriv f 0 = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ b, f b = b ^ 2 * g b := by
  have he : dslope f 0 0 = 0 := by simpa using hd
  obtain ⟨g, hg, h⟩ := divide (hf.dslope 0) he
  refine ⟨g, hg, fun b => ?_⟩
  have hh := sub_smul_dslope f 0 b
  rw [smul_eq_mul, h, hz, sub_zero, sub_zero] at hh
  rw [← hh]
  ring

def surface (h C : ℝ) := h / (2 * C)
def defect (r C κ : ℝ) := C ^ 2 / r - r / (4 * κ ^ 2)

theorem defect_zero {h C : ℝ} (hh : 0 < h) (_hc : 0 < C) :
    defect h C (surface h C) = 0 := by
  unfold defect surface
  field_simp
  ring

theorem horizon_quotient {h : ℝ} {C : ℝ → ℝ} (hh : 0 < h) (hc : 0 < C h)
    (hC : AnalyticAt ℝ C h) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g h ∧
      ∀ r, defect r (C r) (surface h (C h)) = (r - h) * g r := by
  refine divide (f := fun r => defect r (C r) (surface h (C h))) ?_ (defect_zero hh hc)
  unfold defect
  fun_prop (disch := exact hh.ne')

/-- The base quadratic form in U,V with z = r-h = -UV.
Here a = V dU and b = U dV, so a b = -z dU dV. -/
theorem kruskal {r z κ L : ℝ} (hr : 0 < r) (hz : 0 < z) (hk : 0 < κ) (hl : 0 < L)
    (a b cross C g : ℝ) (hab : a * b = -z * cross) (hg : defect r C κ = z * g) :
    C ^ 2 / (L * (r * z)) * (a + b) ^ 2 -
      r * z / L * ((a - b) / (2 * κ * z)) ^ 2 =
    g / L * (a + b) ^ 2 - r / (κ ^ 2 * L) * cross := by
  have hg' := (eq_div_iff hz.ne').mpr (by rw [mul_comm]; exact hg.symm :
    g * z = defect r C κ)
  have hh : cross = -(a * b) / z := by rw [eq_div_iff hz.ne', hab]; ring
  rw [hg', hh, defect]
  field_simp
  ring

/-- Both the corotating shift and the horizon-gauged electric potential
are multiples of z. -/
theorem regular_one_form {κ z : ℝ} (hk : 0 < κ) (hz : 0 < z)
    (F g a b : ℝ) (hf : F = z * g) :
    F * ((a - b) / (2 * κ * z)) = g * (a - b) / (2 * κ) := by
  rw [hf]
  field_simp

/-- At the bifurcation surface the off-diagonal metric coefficient
is nonzero. -/
theorem null_block {h κ L : ℝ} (hh : 0 < h) (hk : 0 < κ) (hl : 0 < L) :
    -(h / (2 * κ ^ 2 * L)) ^ 2 < 0 := by
  exact neg_neg_of_pos (by positivity)

/-- Angular chart X = sin θ cos φ, Y = sin θ sin φ.
B = C²/(L cos² θ) and B - L = sin² θ D. -/
theorem polar_chart {X Y : ℝ} (hp : 0 < X ^ 2 + Y ^ 2)
    (dX dY B L D H : ℝ) (hd : B - L = (X ^ 2 + Y ^ 2) * D) :
    B * (X * dX + Y * dY) ^ 2 / (X ^ 2 + Y ^ 2) +
      L * (X ^ 2 + Y ^ 2) * ((X * dY - Y * dX) / (X ^ 2 + Y ^ 2) + H) ^ 2 =
    L * (dX ^ 2 + dY ^ 2) + D * (X * dX + Y * dY) ^ 2 +
      2 * L * (X * dY - Y * dX) * H + L * (X ^ 2 + Y ^ 2) * H ^ 2 := by
  rw [show B = L + (X ^ 2 + Y ^ 2) * D by linarith]
  field_simp
  ring

theorem polar_gauge {S : ℝ} (hs : 0 < S) (b j : ℝ) :
    (S * b) * (j / S) = b * j := by field_simp

theorem polar_quotient {C L : ℝ → ℝ} (hC : AnalyticAt ℝ C 0)
    (hL : AnalyticAt ℝ L 0) (hl : 0 < L 0) (ha : C 0 = L 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ S, C S ^ 2 / (L S * (1 - S)) - L S = S * g S := by
  have hd : AnalyticAt ℝ (fun S => C S ^ 2 / (L S * (1 - S)) - L S) 0 :=
    by fun_prop (disch := simp [hl.ne'])
  obtain ⟨g, hg, he⟩ := divide hd (by rw [ha]; field_simp; ring)
  exact ⟨g, hg, fun S => by simpa only [sub_zero] using he S⟩

theorem area_density {L C : ℝ} (hl : 0 < L) (hc : 0 < C) :
    Real.sqrt (C ^ 2 / L * L) = C := by
  rw [div_mul_cancel₀ _ hl.ne', Real.sqrt_sq hc.le]

theorem rod_law {C : ℝ} (hc : 0 < C) (h : ℝ) :
    surface h C * (4 * Real.pi * C) = 2 * Real.pi * h := by
  unfold surface
  field_simp
  ring

end RotationHorizon
