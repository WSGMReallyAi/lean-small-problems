module

public import LeanSmallProblems.Erdos677.ReturnFree

/-!
# 两个第四位提升都在同一真实标号下实现

固定早段和标号，只要求目标整商模 81 为 43。b ≥ 3 时两种商的
剩余类都在任意高处实现。没有把这些代表当成最早覆盖。
-/

@[expose] public section
namespace Erdos677.TernarySharp
open PascalPeak TernaryStep TernaryImage TernaryCover

variable {k x y b h j a : ℕ}

lemma attaining (hb : 3 ≤ b) :
    (∃ s, C (2 * 3 ^ b) s = 16) ∧ ∃ s, C (2 * 3 ^ b) s = 70 := by
  induction b, hb using Nat.le_induction with
  | base =>
    have hv : C 6 10 = 70 := by
      have h : C 6 10 = C 2 3 * (R 2 3 * (1 + 3 * 2 * (1 - 3 * 3 + 9 * 3 ^ 2 - 27 * 3 ^ 3))) := by
        simpa only [Nat.cast_ofNat] using middle 2 3
      rw [h, TernarySix.first]
      decide
    have hh : C 18 30 = 16 := by
      have h : C 18 30 = C 6 10 * R 6 10 := by
        simpa only [Nat.cast_ofNat] using TernaryStep.zero 6 10
      rw [h, hv]
      decide
    refine ⟨⟨90, ?_⟩, 91, ?_⟩
    · change C (3 * 18) (3 * 30) = 16
      rw [TernaryStep.zero, hh]
      decide
    change C (3 * 18) (3 * 30 + 1) = 70
    rw [middle, hh]
    decide
  | succ n hn ih =>
    have hd : 27 ∣ 2 * 3 ^ n := dvd_mul_of_dvd_right (pow_dvd_pow 3 hn) _
    have step (v : ZMod 81) (h : ∃ s, C (2 * 3 ^ n) s = v) :
        ∃ s, C (2 * 3 ^ (n + 1)) s = v := by
      obtain ⟨s, hs⟩ := h
      exact ⟨3 * s, by rw [show 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) by ring, remove _ _ hd,
        Nat.mul_div_cancel_left _ (by decide), hs]⟩
    exact ⟨step _ ih.1, step _ ih.2⟩

lemma realize (hk : k = 2 * 3 ^ b) (hh : h ∣ budget (k - 1))
    (hn : target x k h ≡ 43 [MOD 81]) (ha : C k a = (43 : ZMod 81) * j) (H : ℕ) :
    ∃ y u, H ≤ y ∧ ReturnFirst.cover x k y ∧ top y (k - 1) = h ∧
      lcmInterval y k = lcmInterval x k * u ∧ u ≡ j [MOD 81] := by
  have hp : 0 < k := by rw [hk]; positivity
  obtain ⟨hw, hw'⟩ := forced_level hk hh hn
  obtain ⟨T, hT⟩ := hw
  have hc : Nat.Coprime 3 T := Nat.prime_three.coprime_iff_not_dvd.mpr fun ht =>
    hw' (by rw [pow_succ, hT]; exact Nat.mul_dvd_mul_left _ ht)
  obtain ⟨y, hy, hv, hl, ha'⟩ := ReturnFree.image hp hT
    (by rw [hk]; exact dvd_mul_left _ _) (hc.pow_left b) hh Nat.prime_three hc 4 a H
  obtain ⟨u, hu⟩ := hv.2
  refine ⟨y, u, hy, hv, hl, hu, ?_⟩
  have hm : bin k a ≡ 43 * j [MOD 81] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ha
  have he := ha'.trans hm
  rw [compare hp hl hu] at he
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 81 43 = 1)
    ((hn.symm.mul_right u).trans he)

theorem both (hb : 3 ≤ b) (hk : k = 2 * 3 ^ b) (hh : h ∣ budget (k - 1))
    (hn : target x k h ≡ 43 [MOD 81]) (H : ℕ) :
    ∀ j : ℕ, (j = 28 ∨ j = 55) → ∃ y u, H ≤ y ∧ ReturnFirst.cover x k y ∧
      top y (k - 1) = h ∧ lcmInterval y k = lcmInterval x k * u ∧ u ≡ j [MOD 81] := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := attaining hb
  rintro j (rfl|rfl)
  · exact realize (a := t) hk hh hn (by rw [hk, ht]; decide) H
  exact realize (a := s) hk hh hn (by rw [hk, hs]; decide) H

lemma large (hk : 0 < k) (hh : h ∣ budget (k - 1))
    (hn : target 0 k h ≡ 43 [MOD 81]) (H : ℕ) :
    ∃ x, H ≤ x ∧ top x (k - 1) = budget (k - 1) ∧ target x k h ≡ 43 [MOD 81] := by
  let Q := k * h * 81
  have hp := Nat.pos_of_dvd_of_pos hh (PascalPack.positive _)
  have hq : 0 < Q := by unfold Q; positivity
  let T := RelayLift.modulus k 1 Q
  have ht : 0 < T := by
    have hc : 0 < RelayDepth.cross k 1 := lcmInterval_pos _ _
    have hu := Nat.lcmUpto_pos (k - 1)
    have hf := Nat.factorial_pos k
    unfold T RelayLift.modulus
    positivity
  have hx : H * T ≡ 0 [MOD T] := (dvd_mul_left _ _).modEq_zero_nat
  refine ⟨H * T, Nat.le_mul_of_pos_right H ht, ?_, ?_⟩
  · have hl := RelayLift.loss_equal hx
    rw [← PascalPeak.base, top, top, Nat.sub_add_cancel hk, hl]
  have hm : lcmInterval (H * T) k ≡ lcmInterval 0 k [MOD Q] :=
    (RelayLift.congruent hx).of_dvd (dvd_mul_left _ _)
  apply Nat.ModEq.trans _ hn
  apply Nat.ModEq.mul_left_cancel' (Nat.mul_pos hk hp).ne'
  rwa [TernaryCover.exact hk hh, TernaryCover.exact hk hh]

theorem nonempty (hb : 3 ≤ b) (hk : k = 2 * 3 ^ b) (H : ℕ) :
    ∃ h x, h ∣ budget (k - 1) ∧ H ≤ x ∧ top x (k - 1) = budget (k - 1) ∧
      target x k h ≡ 43 [MOD 81] := by
  have hk' : 54 ≤ k := by
    rw [hk]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
  have hp : 0 < k := by omega
  have hc : Nat.Coprime 43 k := by
    rw [hk]
    exact (show Nat.Coprime 43 2 by decide).mul_right
      ((show Nat.Coprime 43 3 by decide).pow_right _)
  have hm : k * budget (k - 1) = Nat.lcmUpto k := by
    rw [budget, Nat.sub_add_cancel hp]
    exact Nat.mul_div_cancel' (Cross.upto hp le_rfl)
  have hd : 43 ∣ budget (k - 1) :=
    hc.dvd_of_dvd_mul_left (hm.symm ▸ Cross.upto (by decide : 0 < 43) (by omega))
  let h := budget (k - 1) / 43
  have hh : h ∣ budget (k - 1) := Nat.div_dvd_of_dvd hd
  have he : 43 * h = budget (k - 1) := Nat.mul_div_cancel' hd
  have hn : target 0 k h = 43 := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos hp (Nat.pos_of_dvd_of_pos hh (PascalPack.positive _)))
    rw [TernaryCover.exact hp hh, lcmInterval_zero_eq_lcmUpto, mul_assoc, mul_comm h, he, hm]
  obtain ⟨x, hx, ht, hv⟩ := large hp hh (by rw [hn]) H
  exact ⟨h, x, hh, hx, ht, hv⟩

end Erdos677.TernarySharp
