module

public import LeanSmallProblems.Erdos677.TernarySix

/-!
# 长度 2·3 ^ b 的二项式系数在模 81 下缺少一个提升
-/

@[expose] public section
namespace Erdos677.TernaryImage
open TernaryStep TernarySix

variable {y b m : ℕ}

lemma lift (l y : ℕ) :
    ∃ m, y / 3 = m ∧
      (C (3 * l) y = C l m * R l m ∨
       C (3 * l) y = C l m * (R l m * (1 + 3 * l * (1 - 3 * m + 9 * m ^ 2 - 27 * m ^ 3))) ∨
       C (3 * l) y = C l m * R l (m + 1)) := by
  obtain ⟨m, h|h|h⟩ := digit y
  · exact ⟨m, by omega, .inl (h ▸ TernaryStep.zero l m)⟩
  · exact ⟨m, by omega, .inr (.inl (h ▸ middle l m))⟩
  exact ⟨m, by omega, .inr (.inr (h ▸ last l m))⟩

section

attribute [local irreducible] C

lemma nine (hw : 3 * C 18 y = 48) : C 18 y = 16 := by
  obtain ⟨m, _, hm⟩ := lift 6 y
  have h₀ : 9 * C 18 y = 9 * C 6 m := by
    rcases hm with h|h|h <;> rw [h] <;> unfold R <;> push_cast <;> ring_nf <;> reduce_mod_char
  have h₁ : 9 * C 6 m = 63 := by
    rw [← h₀, show 9 * C 18 y = 3 * (3 * C 18 y) by ring, hw]
    decide
  obtain ⟨t, ht, hc⟩ := six h₁
  have hf : C 18 y = C 6 m * 28 ∨ C 18 y = C 6 m * 73 := by
    rcases hm with h|h|h
    · left
      rw [h]
      apply congrArg (fun z => C 6 m * z)
      rw [ht]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    · right
      rw [h]
      apply congrArg (fun z => C 6 m * z)
      rw [ht]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    left
    rw [h]
    apply congrArg (fun z => C 6 m * z)
    rw [ht]
    unfold R
    push_cast
    ring_nf
    reduce_mod_char
  rcases hf with hf|hf <;> rcases hc with hc|hc
  · rw [hf, ← mul_assoc, hc] at hw
    exact absurd hw (by decide)
  · rw [hf, hc]; decide
  · rw [hf, ← mul_assoc, hc] at hw
    exact absurd hw (by decide)
  rw [hf, hc] at hw
  exact absurd hw (by decide)

lemma third (hw : 3 * C 54 y = 48) : C 54 y = 16 ∨ C 54 y = 70 := by
  obtain ⟨m, _, hm⟩ := lift 18 y
  have hf : C 54 y = C 18 m ∨ C 54 y = C 18 m * 55 := by
    rcases hm with h|h|h
    · left
      rw [h]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    · right
      rw [h]
      unfold R
      push_cast
      ring_nf
      reduce_mod_char
    left
    rw [h]
    unfold R
    push_cast
    ring_nf
    reduce_mod_char
  rcases hf with hf|hf
  · rw [hf] at hw ⊢
    exact .inl (nine hw)
  have hh : 3 * C 18 m = 48 := by
    rw [← hw, hf]
    ring_nf
    reduce_mod_char
  rw [hf, nine hh]
  exact .inr (by decide)

theorem remove (l : ℕ) (y : ℕ) (hl : 27 ∣ l) :
    C (3 * l) y = C l (y / 3) := by
  obtain ⟨m, he, hm⟩ := lift l y
  rw [he]
  obtain ⟨n, rfl⟩ := hl
  rcases hm with h|h|h <;> rw [h] <;> unfold R <;> push_cast <;> ring_nf <;> reduce_mod_char

theorem four (hb : 1 ≤ b) (hw : 3 * C (2 * 3 ^ b) y = 48) :
    C (2 * 3 ^ b) y = 16 ∨ C (2 * 3 ^ b) y = 70 := by
  by_cases h : b < 3
  · rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
    · change 3 * C 6 y = 48 at hw
      have hl : 9 * C 6 y = 63 := by rw [show 9 * C 6 y = 3 * (3 * C 6 y) by ring, hw]; decide
      obtain ⟨_, _, he|he⟩ := six hl
      · exact absurd (hw.symm.trans he) (by decide)
      exact .inr he
    exact .inl (nine hw)
  clear hb
  replace h : 3 ≤ b := by omega
  induction b, h using Nat.le_induction generalizing y with
  | base => exact third hw
  | succ b h ih =>
    have hd : 27 ∣ 2 * 3 ^ b := dvd_mul_of_dvd_right (pow_dvd_pow 3 h) _
    rw [show 2 * 3 ^ (b + 1) = 3 * (2 * 3 ^ b) by ring, remove _ _ hd] at hw ⊢
    exact ih hw

end

theorem residues (hb : 1 ≤ b) (h : bin (2 * 3 ^ b) y ≡ 16 [MOD 27]) :
    bin (2 * 3 ^ b) y ≡ 16 [MOD 81] ∨ bin (2 * 3 ^ b) y ≡ 70 [MOD 81] := by
  have hh : 3 * bin (2 * 3 ^ b) y ≡ 48 [MOD 81] := h.mul_left' 3
  rw [← ZMod.natCast_eq_natCast_iff] at hh
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  push_cast at hh ⊢
  exact four hb hh

theorem missing (hb : 1 ≤ b) (y : ℕ) : ¬ bin (2 * 3 ^ b) y ≡ 43 [MOD 81] := by
  intro h
  have hh : bin (2 * 3 ^ b) y ≡ 16 [MOD 27] :=
    (h.of_dvd (by decide : 27 ∣ 81)).trans (by decide)
  rcases residues hb hh with he|he
  · exact absurd (h.symm.trans he) (by decide)
  exact absurd (h.symm.trans he) (by decide)

end Erdos677.TernaryImage
