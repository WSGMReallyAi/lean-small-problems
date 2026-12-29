module

public import LeanSmallProblems.Erdos677.ReadJoint

/-!
# 共同模数上的所有读数相同，仍可改变单向整除
-/

@[expose] public section
namespace Erdos677.ReadAlias
open Finset ReadBase ReadMass ReadJoint

def top (n t : ℕ) := Nat.lcmUpto n * modulus n t

variable {n t s r d q : ℕ}

lemma last (ht : n < t) : t ≤ top n t := by
  have h := whole n (t-(n+1))
  rw [show t-(n+1)+n+1 = t by omega] at h
  unfold top
  rw [h]
  apply Nat.le_of_dvd (lcmInterval_pos _ _)
  exact dvd_lcmInterval (by omega) (by omega)

lemma shift (x : ℕ) (hd : Nat.lcmUpto n * q ∣ d) (j : ℕ) :
    coeff n (d+x) j ≡ coeff n x j [ZMOD q] := by
  have hh (h) (hl : h ≤ n) : ((d+x).choose h : ℤ) ≡ x.choose h [ZMOD q] := by
    have he := Packets.choose_shift x hd hl
    rw [Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.lcmUpto_pos _)] at he
    exact he
  unfold coeff
  apply Int.ModEq.sum
  intro h h'
  exact ((hh h (Nat.le_of_lt_succ (mem_range.mp h'))).mul_left _).mul_right _

lemma transfer (hn : 0 < n) (ht : n < t) (hs : n < s)
    (he : ∀ i, coeff n s i ≡ coeff n t i [ZMOD q]) :
    q ∣ modulus n s ↔ q ∣ modulus n t := by
  rw [← pair_iff hn hs,← pair_iff hn ht]
  have hx (i j : ℕ) := (he i).mul (he j)
  exact ⟨fun h i hi j hj hij => Int.modEq_zero_iff_dvd.mp
    ((hx i j).symm.trans (Int.modEq_zero_iff_dvd.mpr (h i hi j hj hij))),
    fun h i hi j hj hij => Int.modEq_zero_iff_dvd.mp
    ((hx i j).trans (Int.modEq_zero_iff_dvd.mpr (h i hi j hj hij)))⟩

theorem twins (hn : 0 < n) (ht : n < t) :
    let s := top n t + t
    let r := top n s + t
    t + (n+1) ≤ s ∧ s + (n+1) ≤ r ∧
    top n t ∣ top n s ∧ ¬ top n s ∣ top n r ∧
    common n t n s = modulus n t ∧ common n s n r = modulus n t ∧
    ∀ f, joint n t n s f ≡ joint n s n r f [ZMOD modulus n t] := by
  intro s r
  have h1 : t + (n+1) ≤ s := by have := last ht; unfold s; omega
  have hs : n < s := by omega
  have h2 : s + (n+1) ≤ r := by have := last hs; unfold r; omega
  have hr : n < r := by omega
  have he : ∀ i, coeff n s i ≡ coeff n t i [ZMOD modulus n t] :=
    shift t (dvd_refl (top n t))
  have hm := (transfer hn ht hs he).mpr (dvd_refl _)
  have hy : modulus n t ∣ modulus n r := (transfer hn ht hr
    (shift t (Nat.mul_dvd_mul_left (Nat.lcmUpto n) hm))).mpr (dvd_refl _)
  have hv : common n s n r = modulus n t := by
    have ha : common n s n r ∣ modulus n s := Nat.gcd_dvd_left _ _
    exact Nat.dvd_antisymm ((transfer hn ht hr
      (shift t (Nat.mul_dvd_mul_left (Nat.lcmUpto n) ha))).mp (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd hm hy)
  refine ⟨h1,h2,Nat.mul_dvd_mul_left _ hm,?_,Nat.gcd_eq_left hm,hv,?_⟩
  · intro hd
    have h := Nat.dvd_of_mul_dvd_mul_left (Nat.lcmUpto_pos n) hd
    change (modulus n s).gcd (modulus n r) = _ at hv
    rw [Nat.gcd_eq_left h] at hv
    have hx := last hs
    unfold top at hx
    rw [hv] at hx
    change s ≤ top n t at hx
    unfold s at hx
    omega
  intro f
  have he' : ∀ i, coeff n r i ≡ coeff n t i [ZMOD modulus n t] :=
    shift t (Nat.mul_dvd_mul_left (Nat.lcmUpto n) hm)
  unfold joint ReadBase.read
  apply Int.ModEq.sum
  intro i _
  exact (he i).symm.mul (Int.ModEq.sum fun j _ =>
    ((he j).trans (he' j).symm).mul_right _)

end Erdos677.ReadAlias
