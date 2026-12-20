module
public import LeanSmallProblems.BlackHoles.RotationDropGram

/-! # Exact transition parameter of a lower envelope of energies -/
@[expose] public section
noncomputable section
namespace RotationDropPhase

variable {X : Type*} (B D : X → ℝ) (m : ℝ)

def ratios : Set ℝ := {r | ∃ x, 0 < D x ∧ r = (m - B x) / D x}
def critical := sSup (ratios B D m)
def wins (p : ℝ) := ∀ x, m ≤ B x + p * D x

variable {B D m}

theorem upper_iff {p : ℝ} (hD : ∀ x, 0 ≤ D x)
    (h₀ : ∀ x, D x = 0 → m ≤ B x) :
    wins B D m p ↔ p ∈ upperBounds (ratios B D m) := by
  constructor
  · intro H r hr
    obtain ⟨x,hx,rfl⟩ := hr
    rw [div_le_iff₀ hx]
    linarith [H x]
  · intro H x
    rcases (hD x).eq_or_lt with h|h
    · simpa only [← h, mul_zero, add_zero] using h₀ x h.symm
    · have e := H (show (m - B x) / D x ∈ ratios B D m from ⟨x,h,rfl⟩)
      rw [div_le_iff₀ h] at e
      linarith

theorem transition {b : ℝ} (hD : ∀ x, 0 ≤ D x) (h₀ : ∀ x, D x = 0 → m ≤ B x)
    (hb : wins B D m b) (h : ∃ x, B x < m) :
    0 < critical B D m ∧ critical B D m ≤ b ∧
    ∀ p, wins B D m p ↔ critical B D m ≤ p := by
  obtain ⟨x,hx⟩ := h
  have hd : 0 < D x := (hD x).lt_of_ne (fun e => hx.not_ge (h₀ x e.symm))
  have hr : (m - B x) / D x ∈ ratios B D m := ⟨x,hd,rfl⟩
  have hu := (upper_iff hD h₀).mp hb
  have hs : BddAbove (ratios B D m) := ⟨b,hu⟩
  refine ⟨lt_of_lt_of_le (div_pos (sub_pos.mpr hx) hd) (le_csSup hs hr),
    csSup_le ⟨_,hr⟩ (fun _ e => hu e), fun p => ?_⟩
  rw [upper_iff hD h₀]
  exact ⟨fun H => csSup_le ⟨_,hr⟩ (fun _ e => H e),
    fun H _ e => (le_csSup hs e).trans H⟩

theorem below {p : ℝ} (h : ¬wins B D m p) :
    ∃ x, B x + p * D x < m := by
  unfold wins at h
  push Not at h
  exact h

theorem inactive {p q : ℝ} (h : wins B D m p) (hp : p < q) {x : X}
    (hd : 0 ≤ D x) (hx : B x + q * D x ≤ m) :
    D x = 0 ∧ B x = m := by
  have e : D x = 0 := by
    by_contra hn
    linarith only [h x,hx,mul_lt_mul_of_pos_right hp (lt_of_le_of_ne hd (Ne.symm hn))]
  have H := h x
  rw [e] at H hx
  exact ⟨e, by linarith⟩

theorem active {x : X} {p : ℝ} (hd : 0 ≤ D x)
    (h₀ : D x = 0 → m ≤ B x) (h : B x + p * D x < m) :
    0 < D x := by
  rcases hd.eq_or_lt with e|e
  · rw [← e] at h
    linarith [h₀ e.symm]
  · exact e

theorem kink {p q : ℝ} {x : X} (h : B x + p * D x = m)
    (hq : q < p) (hd : 0 < D x) :
    B x + q * D x = m - (p - q) * D x ∧ B x + q * D x < m := by
  constructor <;> linarith [mul_lt_mul_of_pos_right hq hd]

theorem ordered {x y : X} {p q : ℝ} (hp : p < q)
    (hx : B x + p * D x ≤ B y + p * D y)
    (hy : B y + q * D y ≤ B x + q * D x) :
    D y ≤ D x := by
  by_contra! h
  linarith only [hx,hy,mul_pos (sub_pos.mpr hp) (sub_pos.mpr h)]

end RotationDropPhase
