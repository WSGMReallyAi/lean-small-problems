module
public import LeanSmallProblems.BlackHoles.RotationMassArea

/-! # Comparing nonlinear and quadratic tests without an attained supremum -/
@[expose] public section
noncomputable section
namespace RotationSplitThreshold

variable {X : Type*} {A R : X → ℝ}

/-- Upper bounds on the gain divided by the scalar gradient cost, including
the separate zero-gradient test. -/
def Bound (A R : X → ℝ) (b : ℝ) : Prop := ∀ x, -R x ≤ b * A x

theorem energy_iff {s : ℝ} :
    (∀ x, 0 ≤ A x / s ^ 2 + R x) ↔ Bound A R (1 / s ^ 2) := by
  have e (x : X) : A x / s ^ 2 = 1 / s ^ 2 * A x := by ring
  constructor
  · intro h x
    linarith [h x, e x]
  · intro h x
    linarith [h x, e x]

theorem sharp {b : ℝ} :
    Bound A R b ↔ (∀ x, A x = 0 → 0 ≤ R x) ∧
       (∀ x, 0 < A x → -R x / A x ≤ b) ∧
       (∀ x, A x < 0 → b ≤ -R x / A x) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => (div_le_iff₀ hx).mpr (h x),
      fun x hx => (le_div_iff_of_neg hx).mpr (h x)⟩
    have g := h x
    rw [hx, mul_zero] at g
    linarith
  · rintro ⟨hz, hp, hn⟩ x
    rcases lt_trichotomy (A x) 0 with h|h|h
    · exact (le_div_iff_of_neg h).mp (hn x h)
    · rw [h, mul_zero]
      linarith [hz x h]
    · exact (div_le_iff₀ h).mp (hp x h)

theorem monotone {s t : ℝ} (ha : ∀ x, 0 ≤ A x)
    (hs : 0 < s) (ht : s ≤ t) (h : ∀ x, 0 ≤ A x / t ^ 2 + R x) :
    ∀ x, 0 ≤ A x / s ^ 2 + R x := by
  intro x
  exact (h x).trans (add_le_add_left
    (div_le_div_of_nonneg_left (ha x) (by positivity) (pow_le_pow_left₀ hs.le ht 2)) _)

theorem compare {Y : Type*} {B Q : Y → ℝ} {b : ℝ}
    (h : Bound A R b)
    (ht : ∀ y, ∀ ε : ℝ, 0 < ε → ∃ x, ∃ t : ℝ, 0 < t ∧
      A x = t * B y ∧ R x ≤ t * (Q y + ε)) : Bound B Q b := by
  intro y
  by_contra! hn
  obtain ⟨x, t, hp, he, hq⟩ := ht y ((-Q y - b * B y) / 2) (by linarith)
  have hm := h x
  rw [he] at hm
  nlinarith only [hq, hm, mul_lt_mul_of_pos_left hn hp]

/-- A bound uniform in field amplitude, after controlling the shift bilinear
form by κ and the nonlinear constitutive matrix below by m. -/
theorem absorb {m κ e x z c : ℝ} (he : 0 < e)
    (hg : m - κ = 2 * e) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hc : c ^ 2 ≤ x * z) :
    e * x - z / e ≤ m * x - κ * x - 2 * c := by
  have hp := sq_nonneg (e * x - c)
  rcases hx.eq_or_lt with h | h
  · subst x
    have : c = 0 := by nlinarith
    rw [this]
    linarith [div_nonneg hz he.le]
  · rw [sub_le_comm, le_div_iff₀ he]
    apply le_of_mul_le_mul_right _ h
    rw [show m = 2 * e + κ by linarith]
    nlinarith only [hp, hc]

theorem coercive {x a r e b s : ℝ} (ha : 0 ≤ a)
    (hb : -(b * s ^ 2) * a ≤ r - e * x)
    (hs : b * s ^ 2 ≤ 1 / 2) :
    a / 2 + e * x ≤ a + r := by
  nlinarith only [hb, mul_le_mul_of_nonneg_right hs ha]

theorem persist {a x e E c E₀ : ℝ} (he : 0 < e)
    (hl : a / 2 + e * x ≤ E) (ht : E = E₀) (hu : E₀ ≤ c) :
    x ≤ (c - a / 2) / e := by
  rw [le_div_iff₀ he]
  nlinarith

end RotationSplitThreshold
