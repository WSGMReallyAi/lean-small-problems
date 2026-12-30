module

public import LeanSmallProblems.Erdos677.ReadScale
public import LeanSmallProblems.Erdos677.PeakCover

/-!
# 同一位置的两种整数权重

长度 n+1，右端点 x+n+1。插值系数和最小公倍数的余因子
在本位都是单位，在其余位置都被本位高层模数整除。
-/

@[expose] public section
namespace Erdos677.PowerCofactor
open Finset ReadLocal

variable {x n i j : ℕ}

def r (x n i : ℕ) : ℤ := ↑(lcmInterval x (n+1) / (x+n+1-i))

def w (x n i : ℕ) : ℤ := ReadBase.coeff n (x+n+1) i

def row (x n i : ℕ) := part n (x+n+1) i

def signBin (n i : ℕ) : ℤ := (-1 : ℤ)^(n-i) * n.choose i

lemma factor (x : ℕ) (hi : i ≤ n) :
    (x+n+1-i) * (lcmInterval x (n+1) / (x+n+1-i)) = lcmInterval x (n+1) :=
  Nat.mul_div_cancel' (dvd_lcmInterval (by omega) (by omega))

theorem off (x : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    (row x n i : ℤ) ∣ r x n j ∧ (row x n i : ℤ) ∣ w x n j := by
  refine ⟨Int.natCast_dvd_natCast.mpr ?_, vanish (by omega) hi hj hne⟩
  unfold row part MirrorCost.debt
  rw [Packets.outside_iff (Nat.lcmUpto_pos n)]
  let a := x+n+1-i
  let b := x+n+1-j
  let c := lcmInterval x (n+1) / b
  have hb : a ∣ b*c := by
    rw [show b*c = lcmInterval x (n+1) from factor x hj]
    exact dvd_lcmInterval (by unfold a; omega) (by unfold a; omega)
  have ha : a ∣ a*c := dvd_mul_right _ _
  rcases lt_or_gt_of_ne hne with h | h
  · have hd := Nat.dvd_sub ha hb
    rw [← Nat.sub_mul] at hd
    exact hd.trans (mul_dvd_mul (Cross.upto (by unfold a b; omega)
      (by unfold a b; omega)) dvd_rfl)
  · have hd := Nat.dvd_sub hb ha
    rw [← Nat.sub_mul] at hd
    exact hd.trans (mul_dvd_mul (Cross.upto (by unfold a b; omega)
      (by unfold a b; omega)) dvd_rfl)

theorem units (x : ℕ) (hi : i ≤ n) :
    IsCoprime (row x n i : ℤ) (r x n i) ∧ IsCoprime (row x n i : ℤ) (w x n i) := by
  refine ⟨?_,Int.isCoprime_iff_gcd_eq_one.mpr ?_⟩
  · apply Nat.Coprime.isCoprime
    apply Nat.coprime_of_dvd
    intro p hp hd he
    obtain ⟨j,hj,hj'⟩ := PeakCover.exists_peak hp (Nat.succ_pos n) x
    rw [mem_Ioc] at hj
    have he' : p ∣ lcmInterval x (n+1) / (x+n+1-(n+1-j)) := by
      by_cases h : i = n+1-j
      · rwa [← h]
      exact hd.trans (Int.natCast_dvd_natCast.mp (off x hi (by omega) h).1)
    rw [show x+n+1-(n+1-j) = x+j by omega] at he'
    exact hp.coprime_iff_not_dvd.mp hj' he'
  · rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact (ReadScale.unit (by omega : n < x+n+1) hi).gcd_eq_one

theorem ratio (x : ℕ) (hi : i ≤ n) :
    signBin n i * r x n i = (PascalPeak.top x n : ℤ) * w x n i := by
  have h : n.choose i * (lcmInterval x (n+1) / (x+n+1-i)) =
      PascalPeak.top x n * ReadScale.mag n (x+n+1) i := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+n+1-i)
    rw [mul_left_comm, factor x hi, ← PascalPeak.split, mul_left_comm _ (PascalPeak.top x n),
      ← ReadScale.entry x hi]
    ring
  have hw : w x n i = (-1 : ℤ)^(n-i) * ↑(ReadScale.mag n (x+n+1) i) := by
    simp only [w,ReadScale.mag,ReadBase.formula hi (by omega : n < x+n+1),
      Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul,
      Int.natAbs_natCast,Nat.cast_mul,mul_assoc]
  rw [hw,signBin,mul_assoc, r,← Nat.cast_mul,h,Nat.cast_mul]
  ring

end Erdos677.PowerCofactor
