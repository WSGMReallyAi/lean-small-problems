module

public import LeanSmallProblems.Erdos677.SyncClear

/-!
# 每个位置独有的最高层与其余位置的共同分母

不假设平衡、连续或其他位置互素。空集的最小公倍数为一。
-/

@[expose] public section
namespace Erdos677.SyncFactors
open Finset SyncClear

def total (S : Finset ℕ) (Z : ℕ → ℕ) (d : ℕ) :=
  S.lcm fun i => (Z i).gcd d

def extra (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) :=
  total S Z d / rest S Z d i

def core (S : Finset ℕ) (Z : ℕ → ℕ) (d : ℕ) := d / total S Z d

def other (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) := d / rest S Z d i

def diff (Z : ℕ → ℕ) (d i : ℕ) := d / (Z i).gcd d

def outside (S : Finset ℕ) (Z : ℕ → ℕ) (d i j : ℕ) :=
  diff Z d j / other S Z d i * (diff Z d i / other S Z d j)

variable {S : Finset ℕ} {Z : ℕ → ℕ} {d i j : ℕ}

lemma divides (S : Finset ℕ) (Z : ℕ → ℕ) (d : ℕ) : total S Z d ∣ d :=
  Finset.lcm_dvd fun i _ => Nat.gcd_dvd_right (Z i) d

lemma rest_le (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) :
    rest S Z d i ∣ total S Z d :=
  Finset.lcm_dvd fun _ hj => dvd_lcm (f := fun j => (Z j).gcd d) (mem_of_mem_erase hj)

lemma away (Z : ℕ → ℕ) (d : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
    (Z j).gcd d ∣ rest S Z d i :=
  dvd_lcm (f := fun l => (Z l).gcd d) (mem_erase.mpr ⟨hne.symm,hj⟩)

lemma single (hd : 0 < d) (S : Finset ℕ) (Z : ℕ → ℕ) (i : ℕ) :
    extra S Z d i ∣ (Z i).gcd d := by
  have hr := rest_dvd S Z d i
  rw [extra,Nat.div_dvd_iff_dvd_mul (rest_le S Z d i) (Nat.pos_of_dvd_of_pos hr hd)]
  apply Finset.lcm_dvd
  intro j hj
  by_cases h : i = j
  · subst j
    exact dvd_mul_left _ _
  · exact dvd_mul_of_dvd_left (away Z d hj h) _

lemma split (S : Finset ℕ) (Z : ℕ → ℕ) (d i : ℕ) :
    core S Z d * extra S Z d i = other S Z d i :=
  Nat.div_mul_div (divides S Z d) (rest_le S Z d i)

lemma support (Z : ℕ → ℕ) (d : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
    other S Z d i ∣ diff Z d j :=
  Nat.div_dvd_div_left (rest_dvd S Z d i) (away Z d hj hne)

theorem allowed (hd : 0 < d) (S : Finset ℕ) (Z : ℕ → ℕ) :
    legal S Z (extra S Z d) d := by
  apply maximum_iff.mpr
  intro i _
  exact Nat.dvd_gcd (single hd S Z i) ((dvd_mul_left _ _).trans (split S Z d i).dvd)

lemma recover (Z : ℕ → ℕ) (d : ℕ) (hj : j ∈ S) (hne : i ≠ j) :
    (Z j).gcd d * other S Z d i * (diff Z d j / other S Z d i) = d := by
  rw [mul_assoc,Nat.mul_div_cancel' (support Z d hj hne),diff,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem scale (Z : ℕ → ℕ) (d : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ((Z i).gcd d * other S Z d i) * ((Z j).gcd d * other S Z d j) *
      outside S Z d i j = d * d := by
  unfold outside
  calc
    _ = ((Z j).gcd d * other S Z d i * (diff Z d j / other S Z d i)) *
      ((Z i).gcd d * other S Z d j * (diff Z d i / other S Z d j)) := by ring
    _ = _ := by rw [recover Z d hj hne,recover Z d hi hne.symm]

theorem private_scale (Z : ℕ → ℕ) (d : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    ((Z i).gcd d * extra S Z d i) * ((Z j).gcd d * extra S Z d j) *
      (core S Z d ^ 2 * outside S Z d i j) = d * d := by
  have hh := scale Z d hi hj hne
  rw [← split S Z d i,← split S Z d j] at hh
  apply Eq.trans _ hh
  ring

end Erdos677.SyncFactors
