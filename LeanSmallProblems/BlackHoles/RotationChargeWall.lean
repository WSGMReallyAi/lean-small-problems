module
public import LeanSmallProblems.BlackHoles.RotationDecision
public import Mathlib.Topology.Order.IntermediateValue

/-! # Two ordered walls from uniform estimates on the reduced equations -/
@[expose] public section
namespace RotationChargeWall

open Set

theorem root {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0)
    (hm : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f y < f x) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ ∀ x ∈ Icc a b, (0 ≤ f x ↔ x ≤ c) ∧ (f x = 0 ↔ x = c) := by
  obtain ⟨c, h, hz⟩ := intermediate_value_Icc' hab hc (show (0 : ℝ) ∈ Icc (f b) (f a)
    from ⟨hb.le, ha.le⟩)
  refine ⟨c, ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩, hz, ?_⟩
  · rintro rfl; linarith
  · rintro rfl; linarith
  intro x hx
  rcases lt_trichotomy x c with e | e | e
  · have hh := hm x hx c h e
    exact ⟨iff_of_true (by linarith) e.le, iff_of_false (by linarith) e.ne⟩
  · simp [e, hz]
  have hh := hm c h x hx e
  exact ⟨iff_of_false (by linarith) e.not_ge, iff_of_false (by linarith) e.ne'⟩

/-- Evaluate the second equation on the moving zero of the first. -/
theorem transport {x y u v : ℝ} {F K : ℝ → ℝ → ℝ} (hxy : x < y)
    (hu : F x u = 0) (hv : F y v = 0)
    (hf : 99 / 100 * |v - u| ≤ |F y v - F y u|)
    (hp : |F y u - F x u| ≤ 41 / 1000 * (y - x))
    (hk : K y u - K x u ≤ -(19 / 10) * (y - x))
    (ht : |K y v - K y u| ≤ 1 / 1000 * |v - u|) :
    K y v - K x u < -(18 / 10) * (y - x) := by
  rw [hv, zero_sub, abs_neg] at hf
  rw [hu, sub_zero] at hp
  linarith [le_abs_self (K y v - K y u)]

theorem separate {a b u v t : ℝ} (ht : 0 < t) (hu : t ≤ u) (hv : t ≤ v)
    (h : |a - b| ≤ t) : b - v < a + u := by
  linarith [(abs_le.mp h).1]

theorem order {a b : ℝ} {f g : ℝ → ℝ} (h : g a < f a)
    (hg : g a = 0) (hf : f b = 0) (hm : 0 ≤ f a ↔ a ≤ b) : a < b := by
  refine (hm.mp (by linarith)).lt_of_ne ?_
  rintro rfl
  linarith

/-- Formula for the value of the cubic on the affine chart. -/
theorem chart {w b y t k : ℝ} (hw : 0 < w) (hb : 0 < b) (hy : 0 < y) (ht : 0 < t)
    (h : k = w * b * (y / t - 1)) :
    (0 < w / 3 * (1 - (t / y) ^ 2) ↔ 0 < k) ∧
    (w / 3 * (1 - (t / y) ^ 2) = 0 ↔ k = 0) := by
  have he : w / 3 * (1 - (t / y) ^ 2) = t * (y + t) / (3 * b * y ^ 2) * k := by
    rw [h]; field_simp; ring
  have hp : 0 < t * (y + t) / (3 * b * y ^ 2) := by positivity
  rw [he, mul_pos_iff_of_pos_left hp, mul_eq_zero, or_iff_right hp.ne']
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem decideSide {lo hi x : ℝ} {C : Prop} (h₁ : x < lo → C)
    (h₂ : lo < x → x < hi → C) (h₃ : x = lo ∨ x = hi → C) (h₄ : hi < x → ¬ C) :
    C ↔ x ≤ hi := by
  refine ⟨fun hc => le_of_not_gt fun hx => h₄ hx hc, ?_⟩
  intro hx
  rcases hx.eq_or_lt with e | e
  · exact h₃ (.inr e)
  rcases lt_trichotomy x lo with a | a | a
  · exact h₁ a
  · exact h₃ (.inl a)
  exact h₂ a e

end RotationChargeWall
