module
public import LeanSmallProblems.BlackHoles.RotationDecision

/-! # An effective stopping test at the cubic scale
The two alternatives are supplied by topology or an excluded ray. -/
@[expose] public section
namespace RotationCutoff
open RotationDecision

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup P]
  [NormedAddCommGroup Y]

def opensAtThree (F : X → P → Y) : Prop :=
  ∃ c a : ℝ, 0 < c ∧ 0 < a ∧ ∀ t : ℝ, 0 < t → t < a →
    ∀ p, ‖p‖ ≤ c * t ^ 3 → ∃ x, ‖x‖ ≤ t ∧ F x p = 0

def gap (F : X → P → Y) : Prop :=
  ∃ d a : ℝ, 0 < d ∧ 0 < a ∧ ∀ s : ℝ, 0 < s → s < a →
    ∃ p, ‖p‖ ≤ s ∧ ∀ x, ‖x‖ ≤ a → d * s ≤ ‖F x p‖

def smallError (F J : X → P → Y) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ e : ℝ, 0 < e → ∃ a : ℝ, 0 < a ∧
    ∀ t : ℝ, 0 < t → t < a → ∀ x p, ‖x‖ ≤ t → ‖p‖ ≤ c * t ^ 3 →
    ‖F x p - J x p‖ ≤ e * t ^ 3

def cubicTest (J : X → P → Y) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → ∃ a : ℝ, 0 < a ∧
    ∀ t : ℝ, 0 < t → t < a → ∀ p, ‖p‖ ≤ c * t ^ 3 →
    ∃ x, ‖x‖ ≤ t ∧ ‖J x p‖ ≤ e * t ^ 3

variable {F J : X → P → Y}

theorem opening (h : opensAtThree F) : covers F ∧ inside F 4 := by
  obtain ⟨c, a, hc, ha, H⟩ := h
  constructor
  · intro r hr
    obtain ⟨t, ht, h'⟩ := exists_between (show 0 < min r a by positivity)
    obtain ⟨htr, hta⟩ := lt_min_iff.mp h'
    refine ⟨c * t ^ 3, by positivity, ?_⟩
    intro p hp
    obtain ⟨x, hx, he⟩ := H t ht hta p hp
    exact ⟨x, hx.trans htr.le, he⟩
  refine ⟨min a c, by positivity, ?_⟩
  intro t ht ht' p hp
  obtain ⟨hta, htc⟩ := lt_min_iff.mp ht'
  apply H t ht hta p
  rw [pow_succ, mul_comm] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right htc.le (by positivity))

theorem exclusion (h : gap F) : ¬ covers F ∧ outside F 2 := by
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
    exact (mul_pos hd ht).not_ge he'
  refine ⟨min a d, by positivity, ?_⟩
  intro s hs h'
  obtain ⟨hta, htd⟩ := lt_min_iff.mp h'
  obtain ⟨p, hp, hh⟩ := H s hs hta
  refine ⟨p, hp, ?_⟩
  intro x hx
  rw [sq]
  exact (mul_le_mul_of_nonneg_right htd.le hs.le).trans (hh x (le_trans hx (min_le_left _ _)))

theorem cutoff (h : opensAtThree F ∨ gap F) (ha : accuracy F J 4) :
    test J 4 ↔ covers F := by
  rcases h with h | h
  · exact iff_of_true (passes (opening h).2 le_rfl ha) (opening h).1
  exact iff_of_false (fails (exclusion h).2 (by decide) ha) (exclusion h).1

theorem cubic (h : opensAtThree F ∨ gap F) (ha : smallError F J) :
    cubicTest J ↔ covers F := by
  rcases h with h | h
  · refine iff_of_true ?_ (opening h).1
    obtain ⟨c, a, hc, hA, H⟩ := h
    refine ⟨c, hc, ?_⟩
    intro e he
    obtain ⟨b, hb, Hb⟩ := ha c hc e he
    refine ⟨min a b, by positivity, ?_⟩
    intro t ht ht' p hp
    obtain ⟨hta, htb⟩ := lt_min_iff.mp ht'
    obtain ⟨x, hx, hf⟩ := H t ht hta p hp
    exact ⟨x, hx, by simpa [hf] using Hb t ht htb x p hx hp⟩
  refine iff_of_false ?_ (exclusion h).1
  obtain ⟨d, a, hd, hA, H⟩ := h
  rintro ⟨c, hc, Hc⟩
  have he : 0 < d * c / 3 := by positivity
  obtain ⟨b, hb, Hb⟩ := ha c hc _ he
  obtain ⟨r, hr, Hr⟩ := Hc _ he
  obtain ⟨t, ht, h'⟩ := exists_between
    (show 0 < min (min a (a / c)) (min b (min r 1)) by positivity)
  simp only [lt_min_iff] at h'
  have htc : c * t ^ 3 < a := by
    rw [mul_comm, ← lt_div_iff₀ hc]
    exact lt_of_le_of_lt (pow_le_of_le_one ht.le h'.2.2.2.le (by decide)) h'.1.2
  obtain ⟨p, hp, hh⟩ := H (c * t ^ 3) (by positivity) htc
  obtain ⟨x, hx, hj⟩ := Hr t ht h'.2.2.1 p hp
  have hp' : 0 < d * c * t ^ 3 := by positivity
  linarith only [hh x (hx.trans h'.1.1.le), hp', hj,
    Hb t ht h'.2.1 x p hx hp, norm_le_norm_sub_add (F x p) (J x p)]

end RotationCutoff
