module

public import LeanSmallProblems.Erdos677.CoverMoments

/-!
# 同一缺项形状上的反例

只保留下标 1、5、38。晚段沿早段最小公倍数 630 的整数倍平移，
商和一次和能同时通过任意大的奇模数。二次和不通过。
-/

@[expose] public section
namespace Erdos677.SparseJoint
open CoverFactors

def window (x : ℕ) := ((x + 1).lcm (x + 5)).lcm (x + 38)
def linear (x : ℕ) := extra 630 x 1 + extra 630 x 5 + extra 630 x 38
def quadratic (x : ℕ) := extra 630 x 1 ^ 2 + extra 630 x 5 ^ 2 + extra 630 x 38 ^ 2

lemma original : window 4 = 630 ∧ window 305 = 630 * 25823 := by decide

lemma factors (t : ℕ) :
    extra 630 (305 + 630 * t) 1 = 16 + 35 * t ∧
    extra 630 (305 + 630 * t) 5 = 30 + 63 * t ∧
    extra 630 (305 + 630 * t) 38 = 48 + 90 * t := by
  rw [CoverMoments.residue (k := 38) (by decide) (by decide : 1 ∈ Finset.Icc 1 38),
    CoverMoments.residue (k := 38) (by decide) (by decide : 5 ∈ Finset.Icc 1 38),
    CoverMoments.residue (k := 38) (by decide) (by decide : 38 ∈ Finset.Icc 1 38)]
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 480000 in
-- 同一证明还需约掉两处可能重复的素因子，并核对三个一次式的整数乘积。
lemma actual {t : ℕ} (ht : Even t) (hu : 407 ∣ 2 * t + 1) :
    window (305 + 630 * t) =
      630 * ((17 + 35 * t) * (31 + 63 * t) * (49 + 90 * t)) := by
  obtain ⟨u, he⟩ := ht
  let a := 306 + 630 * t
  let b := 310 + 630 * t
  let c := 343 + 630 * t
  have ha : a.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have h := Nat.dvd_sub h₂ h₁
    rw [show c - a = 37 by unfold a c; apply Nat.sub_eq_of_eq_add; ring] at h
    have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp h
    subst p
    have h₃ := Nat.dvd_sub (dvd_mul_of_dvd_right
      ((by decide : 37 ∣ 407).trans hu) 315) h₁
    rw [show 315 * (2 * t + 1) - a = 9 by
      unfold a; apply Nat.sub_eq_of_eq_add; ring] at h₃
    exact (by decide : ¬37 ∣ 9) h₃
  have hb : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    have h := Nat.dvd_sub h₂ h₁
    rw [show c - b = 33 by unfold b c; apply Nat.sub_eq_of_eq_add; ring,
      show 33 = 3 * 11 by decide] at h
    unfold b at h₁
    rcases hp.dvd_or_dvd h with hv|hv
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hv
      subst p
      have h₃ := Nat.dvd_sub h₁ (dvd_mul_of_dvd_left (by decide : 3 ∣ 630) t)
      rw [Nat.add_sub_cancel] at h₃
      exact (by decide : ¬3 ∣ 310) h₃
    have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hv
    subst p
    have h₃ := Nat.dvd_sub (dvd_mul_of_dvd_right
      ((by decide : 11 ∣ 407).trans hu) 315) h₁
    rw [show 315 * (2 * t + 1) - (310 + 630 * t) = 5 by
      apply Nat.sub_eq_of_eq_add; ring] at h₃
    exact (by decide : ¬11 ∣ 5) h₃
  have hc : (a.lcm b).Coprime c :=
    Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) (ha.mul_left hb)
  clear hu
  have hg : a.gcd b = 2 := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
    rw [show b - a = 4 by unfold b a; apply Nat.sub_eq_of_eq_add; ring] at h
    have hd : a.gcd b ∣ 2 := by
      have hh := Nat.dvd_sub (Nat.gcd_dvd_left a b) (dvd_mul_of_dvd_left h (76 + 315 * u))
      rwa [show a - 4 * (76 + 315 * u) = 2 by
        unfold a; rw [he]; apply Nat.sub_eq_of_eq_add; ring] at hh
    exact Nat.dvd_antisymm hd (Nat.dvd_gcd (by unfold a; omega) (by unfold b; omega))
  have hv := Nat.gcd_mul_lcm a b
  rw [hg] at hv
  rw [window, show 305 + 630 * t + 1 = a by unfold a; omega,
    show 305 + 630 * t + 5 = b by unfold b; omega,
    show 305 + 630 * t + 38 = c by unfold c; omega, hc.lcm_eq_mul]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← mul_assoc, hv]
  unfold a b c
  ring

theorem family {Q : ℕ} (ho : Odd Q) (hQ : 27 < Q) (H : ℕ) :
    ∃ t, H ≤ t ∧ window 4 ∣ window (305 + 630 * t) ∧
      window (305 + 630 * t) / window 4 ≡ 1 [MOD Q] ∧
      Q ∣ linear (305 + 630 * t) ∧ ¬Q ∣ quadratic (305 + 630 * t) := by
  obtain ⟨v, hv⟩ := (show Odd 407 by decide).mul ho
  let s := v * (v + 1) + H * (407 * Q) ^ 2
  let t := s + s
  have h₀ : H ≤ H * (407 * Q) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hu : 407 * Q ∣ 2 * t + 1 := by
    refine ⟨(407 * Q) * (1 + 4 * H), ?_⟩
    unfold t s
    rw [hv]
    ring
  have ht := (dvd_mul_left Q 407).trans hu
  have he := actual (t := t) ⟨s, rfl⟩ ((dvd_mul_right _ _).trans hu)
  obtain ⟨h₁, h₂, h₃⟩ := factors t
  rw [original.1]
  refine ⟨t, by unfold t s; omega, he.symm ▸ dvd_mul_right _ _, ?_, ?_, ?_⟩
  · rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < 630),
      show (17 + 35 * t) * (31 + 63 * t) * (49 + 90 * t) =
        1 + (2 * t + 1) * (99225 * t ^ 2 + 101430 * t + 25822) by ring]
    simpa using (dvd_mul_of_dvd_left ht
      (99225 * t ^ 2 + 101430 * t + 25822)).modEq_zero_nat.add_left 1
  · rw [linear, h₁, h₂, h₃, show 16 + 35 * t + (30 + 63 * t) + (48 + 90 * t) =
      94 * (2 * t + 1) by ring]
    exact dvd_mul_of_dvd_right ht _
  intro h
  have hd := dvd_mul_of_dvd_right h 2
  rw [quadratic, h₁, h₂, h₃, show 2 * ((16 + 35 * t) ^ 2 + (30 + 63 * t) ^ 2 +
    (48 + 90 * t) ^ 2) = 27 + (2 * t + 1) * (13294 * t + 6893) by ring] at hd
  have hz := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ht (13294 * t + 6893))).mpr hd
  exact hQ.not_ge (Nat.le_of_dvd (by decide : 0 < 27) hz)

end Erdos677.SparseJoint
