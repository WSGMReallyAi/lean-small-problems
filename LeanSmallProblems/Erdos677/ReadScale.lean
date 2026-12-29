module

public import LeanSmallProblems.Erdos677.ReadHalf

/-!
# 把任意系数分为高层和一个只依赖相位的正整数
-/

@[expose] public section
namespace Erdos677.ReadScale
open Finset ReadBase ReadLocal ReadMass

def mag (n t i : ℕ) := (coeff n t i).natAbs
def weight (n t i : ℕ) := mag n t i * part n t i / modulus n t

variable {n t i j x y : ℕ}

lemma scaled (ht : n < t) (hi : i ≤ n) :
    modulus n t * weight n t i = mag n t i * part n t i := by
  apply Nat.mul_div_cancel'
  apply Finset.lcm_dvd
  intro j hj
  by_cases he : j = i
  · subst j; exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_left (Int.natCast_dvd.mp
    (vanish ht (Nat.le_of_lt_succ (mem_range.mp hj)) hi he)) _

lemma positive (ht : n < t) (hi : i ≤ n) : 0 < weight n t i := by
  apply Nat.pos_of_mul_pos_left (a := modulus n t)
  rw [scaled ht hi]
  exact Nat.mul_pos (Nat.pos_of_ne_zero (ReadDigit.nonzero hi ht)) (ReadMass.positive ht hi)

lemma unit (ht : n < t) (hi : i ≤ n) : (part n t i).Coprime (mag n t i) := by
  have hh := forward hi ht (dvd_refl (part n t i)) i
  rw [delta hi hi,ite_eq_left rfl] at hh
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rw [Nat.gcd_comm]
  have he {q : ℕ} (hd : q ∣ part n t i) (hv : q ∣ mag n t i) : q ∣ 1 := by
    have h := (hh.of_dvd (Int.natCast_dvd_natCast.mpr hd)).symm.trans
      (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hv))
    exact_mod_cast Int.modEq_zero_iff_dvd.mp h
  exact Nat.eq_one_of_dvd_one (he (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))

lemma extend (ht : n < t) (hi : i ≤ n) (hj : j ≤ n) (he : i ≠ j) :
    mag n t i * part n t i ∣ (mag n t i).lcm (mag n t j) :=
  (unit ht hi).symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
    ((Int.natCast_dvd.mp (vanish ht hi hj he)).trans (Nat.dvd_lcm_right _ _))

theorem pair (ht : n < t) (hi : i ≤ n) (hj : j ≤ n) (he : i ≠ j) :
    (mag n t i).lcm (mag n t j) =
      modulus n t * (weight n t i).lcm (weight n t j) := by
  rw [← Nat.lcm_mul_left,scaled ht hi,scaled ht hj]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd ((dvd_mul_right _ _).trans (Nat.dvd_lcm_left _ _))
      ((dvd_mul_right _ _).trans (Nat.dvd_lcm_right _ _))
  apply Nat.lcm_dvd (extend ht hi hj he)
  rw [Nat.lcm_comm]
  exact extend ht hj hi he.symm

lemma entry (x : ℕ) (hi : i ≤ n) :
    PascalPeak.den x n * n.choose i = (x+n+1-i) * mag n (x+n+1) i := by
  have h := Cross.at_member (m := x) (k := n+1) (x := x+n+1-i)
    (l := n-i) (r := i) (by omega) (by omega)
  rw [Nat.add_sub_cancel,Nat.choose_symm hi,Cross.rest,
    show x+n+1-i+i = x+n+1 by omega,show x+(n+1) = x+n+1 by omega] at h
  rw [mag,formula hi (by omega),Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,PascalPeak.den]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,Int.natAbs_natCast,one_mul]
  rw [h,mul_comm ((x+n+1-i-1).choose (n-i))]

theorem phase (x : ℕ) (hi : i ≤ n) :
    weight n (x+n+1) i * ((x+n+1-i).gcd (Nat.lcmUpto n) * PascalPeak.top x n) =
      Nat.lcmUpto n * n.choose i := by
  let t := x+n+1
  let h := (t-i).gcd (Nat.lcmUpto n)
  have ht : n < t := by unfold t; omega
  have hx : part n t i * h = t-i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply Nat.eq_of_mul_eq_mul_left (PascalPeak.pos x n)
  calc
    _ = (PascalPeak.den x n * PascalPeak.top x n) * weight n t i * h := by unfold h t; ring
    _ = Nat.lcmUpto n * (mag n t i * (part n t i * h)) := by
      rw [PascalPeak.split,← whole n x]
      change Nat.lcmUpto n * modulus n t * _ * _ = _
      rw [mul_assoc (Nat.lcmUpto n) (modulus n t),scaled ht hi]
      ring
    _ = _ := by
      rw [hx,mul_comm (mag n t i),← entry x hi]
      ring

theorem periodic (hi : i ≤ n) (he : x ≡ y [MOD Nat.lcmUpto n]) :
    weight n (x+n+1) i = weight n (y+n+1) i := by
  have hh := (he.add_right (n+1-i)).gcd_eq
  rw [show x+(n+1-i) = x+n+1-i by omega,show y+(n+1-i) = y+n+1-i by omega] at hh
  have hp : PascalPeak.top x n = PascalPeak.top y n := by
    unfold PascalPeak.top
    rw [Period.periodic (k := n+1) he]
  have h := (phase x hi).trans (phase y hi).symm
  rw [hh,hp] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)) (PascalPeak.top_pos _ _)) h

end Erdos677.ReadScale
