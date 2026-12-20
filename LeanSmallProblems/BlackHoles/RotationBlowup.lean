module
public import LeanSmallProblems.BlackHoles.RotationDecision

/-! # Quadratic opening versus an obstruction along a curved charge path -/
@[expose] public section
namespace RotationBlowup
open RotationDecision

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup P]
  [NormedAddCommGroup Y]

def opensAtTwo (F : X → P → Y) : Prop :=
  ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ t : ℝ, 0 < t → t < a →
    ∀ p, ‖p‖ ≤ c * t ^ 2 → ∃ x, ‖x‖ ≤ t ∧ F x p = 0

def gap (F : X → P → Y) : Prop :=
  ∃ d a : ℝ, 0 < d ∧ 0 < a ∧ ∀ s : ℝ, 0 < s → s < a →
    ∃ p, ‖p‖ ≤ s ∧ ∀ x, ‖x‖ ≤ a → d * s ^ 2 ≤ ‖F x p‖

variable {F J : X → P → Y}

theorem opening (h : opensAtTwo F) : covers F ∧ inside F 3 := by
  obtain ⟨c, a, hc, ha, H⟩ := h
  constructor
  · intro r hr
    obtain ⟨t, ht, h'⟩ := exists_between (show 0 < min r a by positivity)
    obtain ⟨htr, hta⟩ := lt_min_iff.mp h'
    refine ⟨c * t ^ 2, by positivity, ?_⟩
    intro p hp
    obtain ⟨x, hx, he⟩ := H t ht hta p hp
    exact ⟨x, hx.trans htr.le, he⟩
  refine ⟨min a c, by positivity, ?_⟩
  intro t ht ht' p hp
  obtain ⟨hta, htc⟩ := lt_min_iff.mp ht'
  apply H t ht hta p
  rw [pow_succ, mul_comm] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right htc.le (by positivity))

theorem exclusion (h : gap F) : ¬ covers F ∧ outside F 3 := by
  obtain ⟨d, a, hd, ha, H⟩ := h
  constructor
  · intro hc
    obtain ⟨r, hr, hs⟩ := hc a ha
    obtain ⟨s, ht, h'⟩ := exists_between (show 0 < min r a by positivity)
    obtain ⟨htr, hta⟩ := lt_min_iff.mp h'
    obtain ⟨p, hp, hh⟩ := H s ht hta
    obtain ⟨x, hx, he⟩ := hs p (hp.trans htr.le)
    have he' := hh x hx
    rw [he, norm_zero] at he'
    exact (mul_pos hd (pow_pos ht 2)).not_ge he'
  refine ⟨min a d, by positivity, ?_⟩
  intro s hs h'
  obtain ⟨hta, htd⟩ := lt_min_iff.mp h'
  obtain ⟨p, hp, hh⟩ := H s hs hta
  refine ⟨p, hp, ?_⟩
  intro x hx
  rw [pow_succ, mul_comm]
  exact (mul_le_mul_of_nonneg_right htd.le (sq_nonneg s)).trans
    (hh x (le_trans hx (min_le_left _ _)))


theorem criterion {good : Prop} (h₁ : good → opensAtTwo F) (h₂ : ¬ good → gap F) :
    covers F ↔ good := by
  exact ⟨fun h => by_contra fun h' => (exclusion (h₂ h')).1 h, fun h => (opening (h₁ h)).1⟩

theorem cutoff {good : Prop} (h₁ : good → opensAtTwo F) (h₂ : ¬ good → gap F)
    (ha : accuracy F J 4) : test J 4 ↔ good := by
  by_cases h : good
  · exact iff_of_true (passes (opening (h₁ h)).2 (by decide) ha) h
  exact iff_of_false (fails (exclusion (h₂ h)).2 (by decide) ha) h

/-- A quadratic lower bound on the homogeneous part localizes every approximate root. -/
theorem localization {c r t D : ℝ} (hc : 0 < c) (ht : 0 < t) (hD : 0 ≤ D)
    (h : c * r ^ 2 ≤ D * t * r + D * t ^ 2) :
    r ≤ max 1 (2 * D / c) * t := by
  by_cases hrt : r ≤ t
  · exact hrt.trans (le_mul_of_one_le_left ht.le (le_max_left _ _))
  have hr : 0 < r := ht.trans (lt_of_not_ge hrt)
  have h' : r ≤ 2 * D / c * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ hr
    nlinarith only [h, mul_le_mul_of_nonneg_left (le_of_not_ge hrt) (mul_nonneg hD ht.le)]
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)

theorem scale (x z v h m : ℝ) :
    h * (x * z) ^ 2 + m * z * (x * z) - z ^ 2 * v = z ^ 2 * (h * x ^ 2 + m * x - v) := by
  ring

open scoped Topology

variable {D : Type*} [TopologicalSpace D]

def boundedRoots (F : X → P → Y) (q : P → ℝ) (dir : P → D) (S : Set D) : Prop :=
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ p, dir p ∈ S → 0 < q p → q p < a →
    ∃ x, ‖x‖ ≤ C * q p ∧ F x p = 0

omit [NormedAddCommGroup P] in
theorem uniform {q : P → ℝ} {dir : P → D} {S : Set D} (hs : IsCompact S)
    (h : ∀ d ∈ S, ∃ U ∈ 𝓝[S] d, boundedRoots F q dir U) : boundedRoots F q dir S := by
  refine hs.induction_on (p := boundedRoots F q dir) ?_ ?_ ?_ h
  · exact ⟨1, 1, one_pos, one_pos, fun _ hp => False.elim hp⟩
  · rintro s t hst ⟨C, a, hc, ha, H⟩
    exact ⟨C, a, hc, ha, fun p hp => H p (hst hp)⟩
  rintro s t ⟨C, a, hc, ha, H⟩ ⟨E, b, he, hb, G⟩
  refine ⟨max C E, min a b, by positivity, by positivity, ?_⟩
  intro p hp hq hl
  obtain ⟨hl₁, hl₂⟩ := lt_min_iff.mp hl
  rcases hp with h₁ | h₂
  · obtain ⟨x, hx, hz⟩ := H p h₁ hq hl₁
    exact ⟨x, hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le), hz⟩
  obtain ⟨x, hx, hz⟩ := G p h₂ hq hl₂
  exact ⟨x, hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le), hz⟩

omit [TopologicalSpace D] in
theorem toBall {q : P → ℝ} {dir : P → D} {S : Set D} (h : boundedRoots F q dir S)
    (h₀ : F 0 0 = 0) {L b : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hq : ∀ p, p ≠ 0 → ‖p‖ < b → dir p ∈ S ∧ 0 < q p ∧ (q p) ^ 2 ≤ L * ‖p‖) :
    opensAtTwo F := by
  obtain ⟨C, a, hc, ha, H⟩ := h
  refine ⟨min b (1 / (L * C ^ 2)), min 1 (C * a), by positivity, by positivity, ?_⟩
  intro t ht ht' p hp
  by_cases hp' : p = 0
  · exact ⟨0, by simpa using ht.le, by simpa [hp'] using h₀⟩
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  have hpb : ‖p‖ < b := by
    apply lt_of_le_of_lt (hp.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg t)))
    exact mul_lt_of_lt_one_right hb (by nlinarith)
  obtain ⟨hs, hpos, hl⟩ := hq p hp' hpb
  have hx : C * q p ≤ t := by
    have hv := hp.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg t))
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hv
    nlinarith only [ht, hv, mul_le_mul_of_nonneg_left hl (sq_nonneg C), mul_pos hc hpos]
  obtain ⟨x, hr, hz⟩ := H p hs hpos (lt_of_mul_lt_mul_left (hx.trans_lt ht₂) hc.le)
  exact ⟨x, hr.trans hx, hz⟩

theorem fromCurve (p : ℝ → P) {L b d : ℝ} (hL : 0 < L) (hb : 0 < b) (hd : 0 < d)
    (h : ∀ t : ℝ, 0 < t → t < b → ‖p t‖ ≤ L * t ∧
      ∀ x, ‖x‖ ≤ b → d * t ^ 2 ≤ ‖F x (p t)‖) : gap F := by
  refine ⟨d / L ^ 2, min b (b * L), by positivity, by positivity, ?_⟩
  intro s hs hs'
  obtain ⟨hp, hx⟩ := h (s / L) (by positivity)
    ((div_lt_iff₀ hL).mpr (lt_min_iff.mp hs').2)
  rw [mul_div_cancel₀ _ hL.ne'] at hp
  refine ⟨p (s / L), hp, ?_⟩
  intro x h'
  have he := hx x (h'.trans (min_le_left _ _))
  rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div] at he
  exact he

end RotationBlowup
