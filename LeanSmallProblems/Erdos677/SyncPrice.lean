module

public import LeanSmallProblems.Erdos677.SyncFactors
public import LeanSmallProblems.Erdos677.SyncTotal

/-!
# 同一两位置分母给出的反向界

允许只满足个别位置的整除。若某个向下偏差恰能被向上偏差抵消，
这对位置必须为整数格提供足够大的因子。
-/

@[expose] public section
namespace Erdos677.SyncPrice
open Finset SyncFactors SyncPair SyncClear

def price (Z t : ℕ → ℕ) (d i j : ℕ) :=
  ((Z i).gcd d * t i) * ((Z j).gcd d * t j)

def covers (S : Finset ℕ) (Z t X : ℕ → ℕ) (d : ℕ) :=
  (∀ i ∈ S, t i ∣ (Z i).gcd d) ∧ reads S Z t X d

variable {S : Finset ℕ} {Z t X : ℕ → ℕ} {d i j : ℕ}

lemma grid (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hi : i ∈ S) (hj : j ∈ S) :
    mass (Z i) d * mass (Z j) d ∣ price Z t d i j *
      (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j)) := by
  have ha (l) (hl : l ∈ S) := SyncClear.single (hz l hl) (hr.1 l hl)
    (hr.2 l hl).1 (hr.2 l hl).2
  rw [price,mul_mul_mul_comm ((Z i).gcd d * t i),mul_assoc ((Z i).gcd d),
    mul_assoc ((Z j).gcd d)]
  exact Nat.mul_dvd_mul (ha i hi) (ha j hj)

theorem threshold (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i)
    (hr : covers S Z t X d) (hi : i ∈ S) (hj : j ∈ S)
    (hu : X i ≤ X j) (ha : Z i < X i) (hb : X j < Z j)
    (h : (Z i + d) * (Z j + d) * (X i * X j) ≤
      (X i + d) * (X j + d) * (Z i * Z j)) :
    4 * mass (X j) d ≤ price Z t d i j := by
  have hh := grid hz hr hi hj
  rw [Nat.dist_eq_sub_of_le ha.le,Nat.dist_eq_sub_of_le_right hb.le] at hh
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb)
  have ht := Nat.pos_of_dvd_of_pos (hr.1 i hi) (Nat.gcd_pos_of_pos_right _ hd)
  have hs := Nat.pos_of_dvd_of_pos (hr.1 j hj) (Nat.gcd_pos_of_pos_right _ hd)
  have hv : 0 < price Z t d i j := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hd) ht)
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hd) hs)
  apply Nat.le_of_mul_le_mul_right _ hp
  exact (SyncPair.bound hd hu (Nat.add_sub_of_le ha.le).symm
    (Nat.add_sub_of_le hb.le).symm h (hz j hj)).trans (Nat.le_of_dvd (Nat.mul_pos hv hp) hh)

theorem dual (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i)
    (hr : reads S Z (extra S Z d) X d) (hi : i ∈ S) (hj : j ∈ S)
    (hu : X i ≤ X j) (ha : Z i < X i) (hb : X j < Z j)
    (h : (Z i + d) * (Z j + d) * (X i * X j) ≤
      (X i + d) * (X j + d) * (Z i * Z j)) :
    4 * mass (X j) d * (core S Z d ^ 2 * outside S Z d i j) ≤ d * d := by
  have hn : i ≠ j := by rintro rfl; omega
  have hc : covers S Z (extra S Z d) X d := ⟨(allowed hd S Z).1,hr⟩
  exact (Nat.mul_le_mul_right _ (threshold hd hz hc hi hj hu ha hb h)).trans
    (private_scale Z d hi hj hn).le

end Erdos677.SyncPrice
