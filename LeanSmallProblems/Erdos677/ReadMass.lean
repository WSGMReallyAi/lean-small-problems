module

public import LeanSmallProblems.Erdos677.ReadLocal
public import LeanSmallProblems.Erdos677.Signal

/-!
# 整段插值同时保留的精确模数
-/

@[expose] public section
namespace Erdos677.ReadMass
open Finset ReadBase ReadLocal MirrorCost

def modulus (n t : ℕ) := (range (n + 1)).lcm (part n t)

variable {n t i j d : ℕ}

lemma factor (t : ℕ) (hi : i ≤ n) : part n t i ∣ modulus n t :=
  dvd_lcm (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma positive (ht : n < t) (hi : i ≤ n) : 0 < part n t i :=
  Nat.div_pos (Nat.gcd_le_left _ (by omega : 0 < t-i))
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _))

lemma pos (ht : n < t) : 0 < modulus n t := by
  apply Nat.pos_of_ne_zero
  exact lcm_ne_zero_iff.mpr fun i hi =>
    (positive ht (Nat.le_of_lt_succ (mem_range.mp hi))).ne'

lemma coprime (ht : n < t) (hi : i ≤ n) (hj : j ≤ n) (hn : i ≠ j) :
    (part n t i).Coprime (part n t j) := by
  apply MirrorCost.coprime (by omega : 0 < t-i)
  have hp := Nat.gcd_pos_of_pos_left (t-j) (show 0 < t-i by omega)
  apply Cross.upto hp
  have ha := Nat.gcd_dvd_left (t-i) (t-j)
  have hb := Nat.gcd_dvd_right (t-i) (t-j)
  rcases lt_or_gt_of_ne hn with h|h
  · have := Nat.le_of_dvd (by omega : 0 < (t-i)-(t-j)) (Nat.dvd_sub ha hb)
    omega
  have := Nat.le_of_dvd (by omega : 0 < (t-j)-(t-i)) (Nat.dvd_sub hb ha)
  omega

lemma reindex (n x : ℕ) :
    (range (n+1)).lcm (fun i => x + n + 1 - i) = lcmInterval x (n+1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have := mem_range.mp hi
    exact dvd_lcmInterval (by omega) (by omega)
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    change i ∣ _
    have hh := dvd_lcm (f := fun j => x + n + 1 - j)
      (show x+n+1-i ∈ range (n+1) from mem_range.mpr (by omega))
    rwa [show x+n+1-(x+n+1-i) = i by omega] at hh

theorem whole (n x : ℕ) :
    Nat.lcmUpto n * modulus n (x+n+1) = lcmInterval x (n+1) := by
  have hd : Nat.lcmUpto n ∣ lcmInterval x (n+1) := by
    apply (Signal.base_dvd x n).trans
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    change i ∣ lcmInterval x (n+1)
    exact dvd_lcmInterval hl (by omega)
  unfold modulus part
  rw [ShiftLevels.join _ (fun i => x+n+1-i) (Nat.lcmUpto_pos _),reindex,
    debt,Nat.gcd_eq_right hd,Nat.mul_div_cancel' hd]

lemma pieces {z : ℤ} :
    (modulus n t : ℤ) ∣ z ↔ ∀ i ≤ n, (part n t i : ℤ) ∣ z := by
  simp only [Int.natCast_dvd,modulus,Finset.lcm_dvd_iff,mem_range,Nat.lt_succ_iff]

lemma singleUnit (h : (d : ℤ) ∣ coeff n t i * coeff n t j)
    (hu : d.Coprime (coeff n t i).natAbs) : (d : ℤ) ∣ coeff n t j := by
  apply Int.natCast_dvd.mpr
  apply hu.dvd_of_dvd_mul_left
  rw [← Int.natAbs_mul]
  exact Int.natCast_dvd.mp h

theorem pair_iff (hn : 0 < n) (ht : n < t) :
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → (d : ℤ) ∣ coeff n t i * coeff n t j) ↔
      d ∣ modulus n t := by
  constructor
  · intro h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    obtain ⟨i,hi,hi'⟩ : ∃ i ≤ n, ¬(p : ℤ) ∣ coeff n t i := by
      by_contra! he
      have hh : (p : ℤ) ∣ ∑ i ∈ range (n + 1), coeff n t i :=
        dvd_sum fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [unit] at hh
      exact hp.not_dvd_one (by exact_mod_cast hh)
    apply dvd_trans _ (factor t hi)
    apply (off_iff hn ht hi).mp
    intro j hj he
    exact singleUnit ((Int.natCast_dvd_natCast.mpr hd).trans (h i hi j hj he))
      ((hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hi')).pow_left e)
  · intro h i hi j hj he
    refine (Int.natCast_dvd_natCast.mpr h).trans (pieces.mpr ?_)
    intro a ha
    by_cases he' : a = i
    · subst a
      exact dvd_mul_of_dvd_right (vanish ht hi hj he) _
    exact dvd_mul_of_dvd_left (vanish ht ha hi he') _

end Erdos677.ReadMass
