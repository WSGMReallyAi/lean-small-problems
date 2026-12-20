module
public import LeanSmallProblems.BlackHoles.RotationSplitThreshold

/-! # Positive pencils on a constrained test space, including singular costs -/
@[expose] public section
noncomputable section
namespace RotationDomainCone

variable {X : Type*} {A B : X → ℝ}

def Pass (A B : X → ℝ) (u : ℝ) := ∀ x, 0 ≤ A x - u * B x

theorem pencil {u : ℝ} :
    Pass A B u ↔ (∀ x, B x = 0 → 0 ≤ A x) ∧
      (∀ x, B x < 0 → A x / B x ≤ u) ∧
      (∀ x, 0 < B x → u ≤ A x / B x) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => (div_le_iff_of_neg hx).mpr (sub_nonneg.mp (h x)),
      fun x hx => (le_div_iff₀ hx).mpr (sub_nonneg.mp (h x))⟩
    simpa [hx] using h x
  · rintro ⟨hz,hn,hp⟩ x
    rcases lt_trichotomy (B x) 0 with h|h|h
    · exact sub_nonneg.mpr ((div_le_iff_of_neg h).mp (hn x h))
    · simpa [h] using hz x h
    · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (hp x h))

theorem zero_cost {u : ℝ} (hu : 0 < u) (h : Pass A B u)
    {x : X} (ha : A x = 0) : B x ≤ 0 := by
  by_contra! hb
  linarith [h x, mul_pos hu hb]

/-- A zero-cost direction can obstruct every positive parameter even
when both quadratic forms vanish on that direction. -/
theorem radical {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c)
    (hc : c = 0) : b = 0 := by
  by_contra hb
  have g := h ((-a-1)/(2*b))
  rw [hc, mul_zero, add_zero] at g
  field_simp at g
  nlinarith

theorem margin {u L : ℝ} (hu : 0 ≤ u) (hb : ∀ x, B x ≤ L * A x) (x : X) :
    (1 - u * L) * A x ≤ A x - u * B x := by
  nlinarith [mul_le_mul_of_nonneg_left (hb x) hu]

theorem exact {u L : ℝ} (hu : 0 < u) (ha : ∀ x, 0 ≤ A x)
    (hb : ∀ x, B x ≤ L * A x)
    (hs : ∀ w < L, ∃ x, w * A x < B x) :
    Pass A B u ↔ u * L ≤ 1 := by
  constructor
  · intro h
    by_contra! hl
    obtain ⟨x,hx⟩ := hs (1/u) ((div_lt_iff₀ hu).mpr (by linarith))
    have g := mul_lt_mul_of_pos_left hx hu
    rw [← mul_assoc, mul_one_div_cancel hu.ne', one_mul] at g
    linarith [h x]
  · intro h x
    exact (mul_nonneg (sub_nonneg.mpr h) (ha x)).trans (margin hu.le hb x)

theorem critical {u L : ℝ} (hu : 0 < u) (h : u * L = 1) (x : X) :
    A x - u * B x = 0 ↔ B x = L * A x := by
  constructor
  · intro e
    apply mul_left_cancel₀ hu.ne'
    rw [← mul_assoc, h, one_mul]
    linarith
  · intro e
    rw [e, ← mul_assoc, h, one_mul, sub_self]

theorem almost {u L : ℝ} (hu : 0 < u) (h : u * L = 1)
    (hs : ∀ w < L, ∃ x, 0 < A x ∧ w * A x < B x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x, 0 < A x ∧ A x - u * B x < ε * A x := by
  obtain ⟨x,hx,g⟩ := hs ((1-ε)/u) ((div_lt_iff₀ hu).mpr (by linarith))
  refine ⟨x,hx,?_⟩
  have z := mul_lt_mul_of_pos_left g hu
  rw [← mul_assoc, mul_div_cancel₀ _ hu.ne'] at z
  linarith

theorem cone {Y : Type*} (C : Y → X → ℝ) (a b : Y) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : ∀ x, 0 ≤ C a x) (hb : ∀ x, 0 ≤ C b x)
    (x : X) : 0 ≤ t * C a x + (1-t) * C b x :=
  add_nonneg (mul_nonneg ht (ha x)) (mul_nonneg (sub_nonneg.mpr ht') (hb x))

end RotationDomainCone
