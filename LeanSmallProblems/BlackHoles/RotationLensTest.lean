module
public import LeanSmallProblems.BlackHoles.RotationDropGram

/-! # Absorption and the truncated Newton tests -/
@[expose] public section
noncomputable section
namespace RotationLensTest

theorem slice {u m h : ℝ} (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hh : 0 ≤ h) (he : h ≤ 1) (hs : m ≤ 1 → h ≤ u) :
    h ^ 2 ≤ u + m := by
  by_cases a : m ≤ 1
  · nlinarith [hs a]
  · nlinarith

theorem tail {r y : ℝ} (hr : 0 < r) (hy : r ≤ y) :
    r / y ^ 2 ≤ 1 / y := by
  have h := hr.trans_le hy
  field_simp
  exact hy

theorem integrate {i s l u b c q : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hl₀ : 0 ≤ l)
    (hi : i ≤ c + 1040 * s + 8 * u) (hu : u ^ 2 ≤ s * l) (hl : l ≤ b + q * i) :
    i ≤ 2 * c + b / q + (2080 + 64 * q) * s := by
  have hp : 0 < q := by linarith
  have hy : 16 * q * u ≤ l + 64 * q ^ 2 * s := by
    rcases hs.eq_or_lt with h|h
    · subst s
      have h₀ : u = 0 := by nlinarith
      rw [h₀]
      linarith
    apply le_of_mul_le_mul_left _ h
    linarith only [hu, sq_nonneg (u - 8 * q * s)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi hp.le, hy, hl]

theorem work {i s w c k b m : ℝ}
    (hk : 0 ≤ k)
    (hi : i ≤ c + k * s) (hs : s ≤ b * (m + w)) (hw : k * b * w ≤ i / 2) :
    i ≤ 2 * (c + k * b * m) := by
  linarith only [hi, mul_le_mul_of_nonneg_left hs hk, hw]

def Bounded (f : ℕ → ℝ) : Prop := ∃ c, ∀ n, f n ≤ c

theorem criterion {i s : ℕ → ℝ} {c k : ℝ} (hk : 0 ≤ k)
    (h : ∀ n, i n ≤ c + k * s n) (reg : Prop) (hreg : Bounded i → reg)
    (hgood : reg → Bounded s) : reg ↔ Bounded s := by
  refine ⟨hgood, ?_⟩
  rintro ⟨b, hb⟩
  exact hreg ⟨c + k * b, fun n => (h n).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hb n) hk) _)⟩

theorem obstruction {i s : ℕ → ℝ} {c k : ℝ} (h : ∀ n, i n ≤ c + k * s n)
    (bad : ¬ Bounded i) (mono : Monotone i) :
    ∃ n, ∀ m ≥ n, i m < 2 * k * s m := by
  unfold Bounded at bad
  push Not at bad
  obtain ⟨n, hn⟩ := bad (2 * c)
  exact ⟨n, fun m hm => by linarith only [h m, hn, mono hm]⟩

end RotationLensTest
