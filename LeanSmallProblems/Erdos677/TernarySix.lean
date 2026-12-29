module

public import LeanSmallProblems.Erdos677.TernaryStep

/-!
# 首个三进层与反射中心

在 ZMod 81 中，乘九后相等表示模九相等，乘三表示模二十七。
当模九为七时，长度六的起点一定形如 9t + 1，值由 t(t + 1) 决定。
-/

@[expose] public section
namespace Erdos677.TernarySix
open TernaryStep

variable {m y t : ℕ}

lemma digit (y : ℕ) : ∃ m, y = 3 * m ∨ y = 3 * m + 1 ∨ y = 3 * m + 2 := by
  exact ⟨y / 3, by omega⟩

lemma first (m : ℕ) : C 2 m = 41 * ((m : ZMod 81) + 1) * (m + 2) := by
  have h : bin 2 m * 2 = (m + 1) * (m + 2) := by
    induction m with
    | zero => simp [bin]
    | succ m ih =>
      unfold bin at *
      rw [show m.succ + 2 = m + 2 + 1 by omega, Nat.choose_succ_succ' _ 1,
        Nat.choose_one_right, add_mul, ih]
      ring
  have hh := congrArg (Nat.cast : ℕ → ZMod 81) h
  unfold C
  push_cast at hh
  have he : (41 : ZMod 81) * 2 = 1 := by decide
  rw [mul_assoc, ← hh, mul_left_comm, he, mul_one]

lemma cast_cancel (m : ℕ) (h : 27 * (m : ZMod 81) ^ 2 = 0) : 3 ∣ m := by
  have h₁ : 27 * m ^ 2 ≡ 0 [MOD 81] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h
  have h₂ : 27 * 3 ∣ 27 * m ^ 2 := Nat.modEq_zero_iff_dvd.mp h₁
  exact Nat.prime_three.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 27)).mp h₂)

lemma first_digit (m : ℕ) (hw : 9 * C 6 m = 63) :
    ∃ t : ℕ, m = 9 * t + 1 ∧ C 6 m = 7 - 9 * (t : ZMod 81) * (t + 1) := by
  obtain ⟨j, hj⟩ := digit m
  have hl : 27 * C 6 m = 27 * C 2 j := by
    rcases hj with h|h|h
    · rw [h, TernaryStep.zero 2]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    · rw [h, middle 2]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    rw [h, last 2]
    unfold R
    push_cast
    ring_nf
    reduce_mod_char
  have he : 27 * (j : ZMod 81) ^ 2 = 0 := by
    calc
      _ = 2 * (27 * C 2 j) - 6 * (63 : ZMod 81) := by
        rw [first]
        ring_nf
        reduce_mod_char
      _ = 0 := by rw [← hl, ← hw]; ring
  obtain ⟨t, rfl⟩ := cast_cancel _ he
  have hh := show (9 : ZMod 81) ≠ 63 by decide
  rcases hj with rfl|rfl|rfl
  · exfalso
    apply hh
    rw [← hw, TernaryStep.zero 2, first]
    unfold R
    push_cast
    ring_nf
    reduce_mod_char
  · refine ⟨t, by omega, ?_⟩
    rw [middle 2, first]
    unfold R
    push_cast
    ring_nf
    reduce_mod_char
    ring_nf
    reduce_mod_char
  exfalso
  apply hh
  rw [← hw, last 2, first]
  unfold R
  push_cast
  ring_nf
  reduce_mod_char

/-- 反射定点对应 t ≡ 1 (mod 3)，再读一位也不再分裂。 -/
theorem six (hw : 9 * C 6 m = 63) :
    ∃ t : ℕ, m = 9 * t + 1 ∧ (3 * C 6 m = 21 ∨ C 6 m = 70) := by
  obtain ⟨t, ht, hc⟩ := first_digit m hw
  refine ⟨t, ht, ?_⟩
  rw [hc, sub_eq_add_neg, ← neg_mul, ← neg_mul, show (-9 : ZMod 81) = 72 by decide]
  obtain ⟨w, h|h|h⟩ := digit t
  · left
    rw [h]
    push_cast
    ring_nf
    reduce_mod_char
  · right
    rw [h]
    push_cast
    ring_nf
    reduce_mod_char
  left
  rw [h]
  push_cast
  ring_nf
  reduce_mod_char

end Erdos677.TernarySix
