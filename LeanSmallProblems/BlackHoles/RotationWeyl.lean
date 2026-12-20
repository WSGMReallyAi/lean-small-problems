module
public import LeanSmallProblems.BlackHoles.RotationModes

/-! # From the axial potentials to the four-dimensional field equations
All curvature expressions are multiplied by the orbit conformal factor.
These are pointwise algebraic checks after the two Killing fields have
been separated. The differential inputs are given in notes/rotation-spacetime.md.
-/
@[expose] public section
noncomputable section
namespace RotationWeyl

/-- Stress divergence gives both closedness of the Weyl form and its
divergence. D = G₁₁ - G₂₂, F = 2 G₁₂. -/
theorem stress {ρ G11 G22 G12 Dr Dz Fr Fz : ℝ}
    (h1 : ρ * (Dr + Fz) = -2 * G11) (h2 : ρ * (Fr - Dz) = -2 * G12) :
    2 * G12 + ρ * Fr - ρ * Dz = 0 ∧
    G11 - G22 + ρ * Dr + ρ * Fz = -(G11 + G22) := by
  constructor <;> linarith

/-- The inverse orbit block in coordinates (τ,φ). -/
theorem block {X ρ : ℝ} (hX : 0 < X) (hr : 0 < ρ) (W : ℝ) :
    let a := -ρ ^ 2 / X + X * W ^ 2
    let b := -(X * W)
    a * X - b ^ 2 = -ρ ^ 2 ∧
    (-X / ρ ^ 2) * a + (-X * W / ρ ^ 2) * b = 1 ∧
    (-X / ρ ^ 2) * b + (-X * W / ρ ^ 2) * X = 0 ∧
    (-X * W / ρ ^ 2) * b + (1 / X - X * W ^ 2 / ρ ^ 2) * X = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- In each direction c is a component of ⋆dχ, b one of dψ.
k is the magnetic weight exp(-α·σ). -/
theorem flux {X ρ k : ℝ} (hX : 0 < X) (hr : 0 < ρ) (hk : 0 < k) (W c b : ℝ) :
    let A := W * b + ρ / (X * k) * c
    ρ * k * ((-X / ρ ^ 2) * A - (-X * W / ρ ^ 2) * b) = -c ∧
    ρ * k * ((-X * W / ρ ^ 2) * A - (1 / X - X * W ^ 2 / ρ ^ 2) * b) =
      -W * c - ρ * k / X * b := by
  dsimp only
  constructor <;> field_simp <;> ring

theorem magnetic {ρ X : ℝ} (_hr : 0 < ρ) (hX : 0 < X) (q₁ q₂ c₁ c₂ : ℝ) :
    -((-ρ / X ^ 2 * q₂) * (-c₂) + (ρ / X ^ 2 * q₁) * c₁) -
    (-(ρ / X ^ 2) * (q₁ * c₁ + q₂ * c₂)) = 0 := by
  field_simp
  ring

/-- The matter contractions at a point in the frame W=0. -/
theorem matter {X ρ k : ℝ} (hX : 0 < X) (hr : 0 < ρ) (hk : 0 < k)
    (c₁ c₂ b₁ b₂ : ℝ) :
    let a₁ := -ρ / (X * k) * c₂
    let a₂ := ρ / (X * k) * c₁
    let e₁ := (c₁ ^ 2 / k + k * b₁ ^ 2) / X
    let e₂ := (c₂ ^ 2 / k + k * b₂ ^ 2) / X
    let t₁ := k * (b₁ ^ 2 / X - X / ρ ^ 2 * a₁ ^ 2)
    let t₂ := k * (b₂ ^ 2 / X - X / ρ ^ 2 * a₂ ^ 2)
    t₁ - t₂ = e₁ - e₂ ∧
    k * (b₁ * b₂ / X - X / ρ ^ 2 * a₁ * a₂) = (c₁ * c₂ / k + k * b₁ * b₂) / X ∧
    2 * k / X * (b₁ ^ 2 + b₂ ^ 2) - (t₁ + t₂) = e₁ + e₂ ∧
    2 * k * X / ρ ^ 2 * (a₁ * b₁ + a₂ * b₂) = -2 / ρ * (b₁ * c₂ - b₂ * c₁) ∧
    -(t₁ + t₂) = ((c₁ ^ 2 + c₂ ^ 2) / k - k * (b₁ ^ 2 + b₂ ^ 2)) / X := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The two independent mixed-index Einstein equations in the Killing plane. -/
theorem orbit {ρ curlQ wedge Lu E T : ℝ} (hr : 0 < ρ)
    (hc : curlQ = -4 * wedge) (hu : Lu = -2 * E - T) :
    curlQ / (2 * ρ) = -2 / ρ * wedge ∧ -(Lu + T) / 2 = E := by
  rw [hc, hu]
  constructor
  · field_simp; ring
  · ring

/-- p = du, t = Q/X, l = 1/ρ. S is one quarter the scalar Gram matrix,
E is the weighted electromagnetic Gram matrix. n₁,n₂ are l times the
derivatives of ν = μ - u/2 and D is the flat Laplacian of ν. -/
theorem base (l p₁ p₂ t₁ t₂ S₁ S₂ S₁₂ E₁ E₂ E₁₂ : ℝ) :
    let G₁ := (p₁ ^ 2 + t₁ ^ 2) / 4 + S₁ + E₁
    let G₂ := (p₂ ^ 2 + t₂ ^ 2) / 4 + S₂ + E₂
    let G₁₂ := (p₁ * p₂ + t₁ * t₂) / 4 + S₁₂ + E₁₂
    let n₁ := G₁ - G₂ - l * p₁ / 2
    let n₂ := 2 * G₁₂ - l * p₂ / 2
    let D := -(G₁ + G₂) + (2 * (E₁ + E₂) + t₁ ^ 2 + t₂ ^ 2 + l * p₁) / 2
    (-D) + l ^ 2 + n₁ - ((2 * l - p₁) ^ 2 + p₁ ^ 2 - 2 * t₂ ^ 2) / 4 =
      2 * S₁ + E₁ - E₂ ∧
    -D - n₁ - (2 * p₂ ^ 2 - 2 * t₁ ^ 2) / 4 = 2 * S₂ + E₂ - E₁ ∧
    n₂ - ((2 * l - p₁) * (-p₂) + p₁ * p₂ + 2 * t₁ * t₂) / 4 =
      2 * S₁₂ + 2 * E₁₂ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ring

end RotationWeyl
