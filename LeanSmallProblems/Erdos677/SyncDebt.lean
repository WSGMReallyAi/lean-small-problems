module

public import LeanSmallProblems.Erdos677.SyncSwap

/-!
# 任意删因子的分母

允许一直删到既约分数。缺少的因子等于使全部交叉整除成立的最小乘数，
也同时控制单点步数与两点偏差的分母。
-/

@[expose] public section
namespace Erdos677.SyncDebt
open Finset SyncClear SyncPrice SyncFactors SyncPair SyncRemainder
open QuotientSquare (gap)

def charge (S : Finset ℕ) (Z t : ℕ → ℕ) (d i : ℕ) :=
  MirrorCost.debt (t i) (other S Z d i)

variable {S : Finset ℕ} {Z t X : ℕ → ℕ} {d i j A B m : ℕ}

lemma pos (hd : 0 < d) (S : Finset ℕ) (Z : ℕ → ℕ) (i : ℕ) :
    0 < other S Z d i := by
  have hr := rest_dvd S Z d i
  exact Nat.div_pos (Nat.le_of_dvd hd hr) (Nat.pos_of_dvd_of_pos hr hd)

lemma extend (hd : 0 < d) (S : Finset ℕ) (Z t : ℕ → ℕ) (i : ℕ) :
    t i ∣ other S Z d i * charge S Z t d i :=
  (MirrorCost.iff_mul (pos hd S Z i)).mp dvd_rfl

theorem exact_iff (hd : 0 < d) (ht : t i ∣ (Z i).gcd d) :
    charge S Z t d i ∣ m ↔
      ∀ j ∈ S, i ≠ j → t i * (Z j).gcd d ∣ d * m := by
  have ht' := ht.trans (Nat.gcd_dvd_right _ _)
  have hp := Nat.pos_of_dvd_of_pos ht' hd
  have hr := rest_dvd S Z d i
  have hh : rest S Z d i * (other S Z d i * m) = d * m := by
    rw [other,← mul_assoc,Nat.mul_div_cancel' hr]
  rw [charge,MirrorCost.iff_mul (pos hd S Z i)]
  constructor
  · intro h j hj he
    rw [← hh,mul_comm (rest _ _ _ _)]
    exact Nat.mul_dvd_mul h (away Z d hj he)
  · intro h
    have hu : rest S Z d i ∣ d / t i * m := by
      apply Finset.lcm_dvd
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      apply Nat.dvd_of_mul_dvd_mul_left hp
      rw [← mul_assoc,Nat.mul_div_cancel' ht']
      exact h j hj hne.symm
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hr hd)
    rw [hh,mul_comm _ (t i)]
    exact (Nat.mul_dvd_mul dvd_rfl hu).trans
      (by rw [← mul_assoc,Nat.mul_div_cancel' ht'])

theorem common (hd : 0 < d) (ht : t i ∣ (Z i).gcd d)
    (hm : ∀ j ∈ S, i ≠ j → (Z i).gcd (Z j) ∣ m) : charge S Z t d i ∣ m := by
  apply (exact_iff hd ht).mpr
  intro j hj he
  rw [← Nat.gcd_mul_lcm,mul_comm _ (Nat.lcm _ _)]
  exact Nat.mul_dvd_mul (Nat.lcm_dvd (ht.trans (Nat.gcd_dvd_right _ _))
    (Nat.gcd_dvd_right _ _)) ((Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (ht.trans (Nat.gcd_dvd_left _ _)))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))).trans (hm j hj he))

theorem term (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (he : ratio S Z d A B) (hi : i ∈ S) :
    mass (Z i) d ∣ charge S Z t d i * gap A B d (Z i) * Nat.dist (Z i) (X i) := by
  have hu := SyncClear.single (hz i hi) (hr.1 i hi) (hr.2 i hi).1 (hr.2 i hi).2
  rw [← mul_assoc] at hu
  apply hu.trans
  apply Nat.mul_dvd_mul _ dvd_rfl
  rw [mul_comm (charge _ _ _ _ _)]
  exact (Nat.mul_dvd_mul dvd_rfl (extend hd S Z t i)).trans
    (by rw [← mul_assoc]; exact Nat.mul_dvd_mul (SyncRemainder.row hd he hi) dvd_rfl)

theorem grid (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hr : covers S Z t X d)
    (hi : i ∈ S) (hj : j ∈ S) (hn : i ≠ j) :
    mass (Z i) d * mass (Z j) d * outside S Z d i j ∣
      d * d * (charge S Z t d i * charge S Z t d j) *
      (Nat.dist (Z i) (X i) * Nat.dist (Z j) (X j)) := by
  have hf (l) : (Z l).gcd d * t l ∣
      ((Z l).gcd d * other S Z d l) * charge S Z t d l := by
    rw [mul_assoc]
    exact Nat.mul_dvd_mul dvd_rfl (extend hd S Z t l)
  have h := (SyncPrice.grid hz hr hi hj).trans
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (hf i) (hf j)) dvd_rfl)
  rw [mul_mul_mul_comm ((Z i).gcd d * other S Z d i)] at h
  rw [← scale Z d hi hj hn,mul_right_comm _ (outside S Z d i j),
    mul_right_comm _ (outside S Z d i j)]
  exact Nat.mul_dvd_mul h dvd_rfl

end Erdos677.SyncDebt
