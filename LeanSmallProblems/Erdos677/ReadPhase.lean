module

public import LeanSmallProblems.Erdos677.ReadScale

/-!
# 校正权重保留的恰是整个相位。相邻两处就保留原有的周期系数
-/

@[expose] public section
namespace Erdos677.ReadPhase
open ReadScale Finset

def code (n x i : ℕ) := Nat.lcmUpto n * n.choose i / weight n (x + n + 1) i

variable {n x y i : ℕ}

theorem decode (x : ℕ) (hi : i ≤ n) :
    code n x i = (x + n + 1 - i).gcd (Nat.lcmUpto n) * PascalPeak.top x n := by
  rw [code,← phase x hi,Nat.mul_div_cancel_left _ (ReadScale.positive (by omega) hi)]

theorem two (x : ℕ) (hi : i < n) :
    (code n x i).gcd (code n x (i+1)) = PascalPeak.top x n := by
  have hc : (x + n + 1 - i).Coprime (x + n + 1-(i+1)) := by
    rw [show x + n + 1 - i = x + n + 1-(i+1)+1 by omega,Nat.coprime_comm]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have he := (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ (Nat.lcmUpto n)) hc).of_dvd_right
    (Nat.gcd_dvd_left _ (Nat.lcmUpto n))
  rw [decode x hi.le,decode x hi,Nat.gcd_mul_right,he.gcd_eq_one]
  simp

theorem unequal (hi : i < n) (hx : x < y)
    (h : lcmInterval x (n + 1) = lcmInterval y (n + 1)) :
    (code n y i).gcd (code n y (i+1)) < (code n x i).gcd (code n x (i+1)) := by
  rw [two _ hi,two _ hi]
  exact PascalPeak.drop h hx

lemma recover (hn : 0 < n)
    (he : ∀ i ≤ n, weight n (x + n + 1) i = weight n (y + n + 1) i) :
    ∀ i ≤ n, (x + n + 1 - i).gcd (Nat.lcmUpto n) = (y + n + 1 - i).gcd (Nat.lcmUpto n) := by
  have hc (i) (hi : i ≤ n) : code n x i = code n y i := by rw [code,code,he i hi]
  have hh : PascalPeak.top x n = PascalPeak.top y n := by
    rw [← two x hn,← two y hn,hc 0 (Nat.zero_le _),hc 1 hn]
  intro i hi
  have hr := hc _ hi
  rw [decode x hi,decode y hi,hh] at hr
  exact Nat.eq_of_mul_eq_mul_right (PascalPeak.top_pos _ _) hr

lemma residues (he : ∀ i ≤ n, (x + n + 1 - i).gcd (Nat.lcmUpto n) =
    (y + n + 1 - i).gcd (Nat.lcmUpto n)) : x ≡ y [MOD Nat.lcmUpto n] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd,← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
  rw [zero_add] at hu
  change d ∣ ((y : ℤ) - x).natAbs
  let i := (x + n + 1) % d
  have hi : i ≤ n := (Nat.mod_lt _ hl).le.trans hu
  have h₁ : i ≡ x + n + 1 [MOD d] := Nat.mod_mod _ _
  have ha := (Nat.modEq_iff_dvd' (by omega : i ≤ x + n + 1)).mp h₁
  have hb := Nat.dvd_gcd ha (Cross.upto hl hu)
  rw [he i hi] at hb
  have h₂ := (Nat.modEq_iff_dvd' (by omega : i ≤ y + n + 1)).mpr (hb.trans (Nat.gcd_dvd_left _ _))
  exact Int.natCast_dvd.mp (((h₁.symm.trans h₂).add_right_cancel' 1).add_right_cancel' n).dvd

theorem complete (hn : 0 < n) :
    (∀ i ≤ n, weight n (x + n + 1) i = weight n (y + n + 1) i) ↔
      x ≡ y [MOD Nat.lcmUpto n] :=
  ⟨fun he => residues (recover hn he),fun he _ hi => periodic hi he⟩

end Erdos677.ReadPhase
