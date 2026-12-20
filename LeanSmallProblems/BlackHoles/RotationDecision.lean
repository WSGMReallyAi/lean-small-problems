module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # A diagonal Taylor test for local coverage of an analytic reduction
The uniform power bounds are inputs from subanalytic geometry. -/
@[expose] public section
namespace RotationDecision
open Filter

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup P]
  [NormedAddCommGroup Y]

def covers (F : X → P → Y) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
    ∀ p, ‖p‖ ≤ s → ∃ x, ‖x‖ ≤ r ∧ F x p = 0

def inside (F : X → P → Y) (l : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t < a →
    ∀ p, ‖p‖ ≤ t ^ l → ∃ x, ‖x‖ ≤ t ∧ F x p = 0

def outside (F : X → P → Y) (d : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ s : ℝ, 0 < s → s < a →
    ∃ p, ‖p‖ ≤ s ∧ ∀ x, ‖x‖ ≤ a → s ^ d ≤ ‖F x p‖

def test (J : X → P → Y) (n : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t < a →
    ∀ p, ‖p‖ ≤ t ^ n → ∃ x, ‖x‖ ≤ t ∧ ‖J x p‖ ≤ t ^ (n * n)

def accuracy (F J : X → P → Y) (n : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 < t → t < a →
    ∀ x p, ‖x‖ ≤ t → ‖p‖ ≤ t ^ n → ‖F x p - J x p‖ ≤ t ^ (n * n)

variable {F J : X → P → Y} {d l n : ℕ}

theorem passes (hi : inside F l) (hn : l ≤ n) (ha : accuracy F J n) : test J n := by
  obtain ⟨a, h, hf⟩ := hi
  obtain ⟨b, h', he⟩ := ha
  refine ⟨min (min a b) 1, by positivity, ?_⟩
  intro t ht h₁ p hp
  simp only [lt_min_iff] at h₁
  obtain ⟨x, hx, h0⟩ := hf t ht h₁.1.1 p
    (hp.trans (pow_le_pow_of_le_one ht.le h₁.2.le hn))
  exact ⟨x, hx, by simpa [h0] using he t ht h₁.1.2 x p hx hp⟩

theorem fails (ho : outside F d) (hn : d < n) (ha : accuracy F J n) : ¬ test J n := by
  obtain ⟨a, h, hf⟩ := ho
  obtain ⟨b, h', he⟩ := ha
  rintro ⟨c, hc, hj⟩
  obtain ⟨t, ht, hs⟩ := exists_between (show (0 : ℝ) < min (min a b) (min c (1 / 2)) by
    positivity)
  simp only [lt_min_iff] at hs
  have h1 : t ≤ 1 := by linarith [hs.2.2]
  have h2 : t ^ n ≤ t := pow_le_of_le_one ht.le h1 (by omega)
  obtain ⟨p, hp, hr⟩ := hf (t ^ n) (pow_pos ht _) (h2.trans_lt hs.1.1)
  obtain ⟨x, hx, hv⟩ := hj t ht hs.2.1 p hp
  have hl := hr x (hx.trans hs.1.1.le)
  rw [← pow_mul] at hl
  have hn' : n * d + 1 ≤ n * n := Nat.mul_lt_mul_of_pos_left hn (by omega)
  have hu := pow_le_pow_of_le_one ht.le h1 hn'
  rw [pow_succ] at hu
  linarith only [hu, hl, hv, norm_le_norm_sub_add (F x p) (J x p),
    he t ht hs.1.2 x p hx hp, mul_lt_mul_of_pos_left hs.2.2 (pow_pos ht (n * d))]

theorem classification (J : ℕ → X → P → Y)
    (hi : covers F → ∃ l, inside F l) (ho : ¬ covers F → ∃ d, outside F d)
    (ha : ∀ n : ℕ, 0 < n → accuracy F (J n) n) :
    ∀ᶠ n in atTop, test (J n) n ↔ covers F := by
  by_cases h : covers F
  · obtain ⟨l, hl⟩ := hi h
    filter_upwards [eventually_ge_atTop l, eventually_gt_atTop 0] with n hn hn'
    exact iff_of_true (passes hl hn (ha n hn')) h
  obtain ⟨d, hd⟩ := ho h
  filter_upwards [eventually_gt_atTop d] with n hn
  exact iff_of_false (fails hd hn (ha n (by omega))) h

end RotationDecision
