module

public import LeanSmallProblems.Erdos677.RelayBox

/-!
# 一轮后的大小检验与无法继续删除的样本

大小条件中的晚段不超过早段是实质约束。对每个长度至少为四的情形，
即便要求损耗严格增加，也可在其余多种检验同时通过时违反这一条。
-/

@[expose] public section
namespace Erdos677.RelayExit
open Finset RelaySweep RelayRound RelayDepth RelayFlank RelayRange RelayTrap
  SquareStep PascalPeak PascalPack

variable {a b c k d r : ℕ} {rs : List Rule} {S : Finset ℕ}

theorem final_iff (hk : 0 < k) (hd : k ≤ d) (hs : step a (a + d) k)
    (hr : complete (a + d) k rs) :
    k * lcmInterval a k ≤ (a + d + 1 + k) * run (retained a k d) rs ↔
    lcmInterval a k = lcmInterval (a + d) k := by
  rw [sweep hk hd hr,common]
  obtain ⟨hl,hu⟩ := (step_iff _ _ _).mp hs
  refine ⟨fun h => RelayBridge.force (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) hl hu (.inl h),fun he => ?_⟩
  rw [he,Nat.gcd_self]
  exact Nat.mul_le_mul_right _ (by omega)

theorem minimal (hk : 0 < k) (hd : k ≤ d) :
    lcmInterval a k = lcmInterval (a + d) k ↔
      lcmInterval (a + d) k ≤ lcmInterval a k ∧
      lcmInterval a k ∣ cross k d ∧ flanks (lcmInterval a k) (a + d) k := by
  constructor
  · intro he
    have h := shared hk hd a
    rw [← he,Nat.gcd_self] at h
    exact ⟨he.ge,h,necessary (by omega) he.dvd⟩
  rintro ⟨hl,hc,hf⟩
  exact Nat.le_antisymm (Nat.le_of_dvd (lcmInterval_pos _ _)
    ((transfer hk hd dvd_rfl hc).mpr hf)) hl

/-- 同一标号下，只要较早的晚段已覆盖 A，之后的窗口就已严格超过 A。 -/
theorem first (hb : lcmInterval a (r + 1) ∣ lcmInterval b (r + 1))
    (ht : top b r = top c r) (hl : b < c) :
    lcmInterval a (r + 1) < lcmInterval c (r + 1) := by
  apply lt_of_le_of_lt (Nat.le_of_dvd (lcmInterval_pos _ _) hb)
  rw [← PascalPeak.split b,← PascalPeak.split c,ht]
  exact Nat.mul_lt_mul_of_pos_right (rise r hl) (top_pos c _)

theorem witnesses (hk : 4 ≤ r + 1) (hs : ∀ p ∈ S, Nat.Prime p) (N H : ℕ) :
    ∃ a d, N ≤ a ∧ r + 1 ≤ d ∧ H ≤ a + d ∧
      Period.loss a (r + 1) < Period.loss (a + d) (r + 1) ∧
      passes a (r + 1) d S ∧ lcmInterval a (r + 1) < lcmInterval (a + d) (r + 1) := by
  let a := Nat.lcmUpto (r + 1) * (N + r + 1)
  have hl : N + r + 1 ≤ a := Nat.le_mul_of_pos_left _ (Nat.lcmUpto_pos _)
  have hz : top a r = PascalPeak.budget r := by
    rw [← PascalPeak.base,top,top,Period.periodic (a := a) (b := 0) (k := r + 1)
      (Nat.modEq_zero_iff_dvd.mpr ((Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _)).trans
        (dvd_mul_right _ _)))]
  obtain ⟨p,hp,h₁,h₂⟩ := PascalTwo.large_prime hk
  obtain ⟨_,hm,ht⟩ := PascalTwo.both hk hp h₁ h₂
    (lcmInterval_pos a (r + 1)) (Signal.base_dvd _ _)
  obtain ⟨d,hd,hH,hb,he,hh⟩ := RelayTrap.high (by omega : r + 1 ≤ a + 1) hm hs H
  refine ⟨a,d,by omega,hd,hH,?_,he,hh⟩
  have hi : top (a + d) r < top a r := by rwa [hb,hz]
  by_contra! h
  exact (not_le_of_gt hi) (Nat.div_le_div_left h (Period.loss_pos _ _))

end Erdos677.RelayExit
