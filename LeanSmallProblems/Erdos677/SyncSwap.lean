module

public import LeanSmallProblems.Erdos677.SyncPrice
public import LeanSmallProblems.Erdos677.SyncRemainder

/-!
# 不预设另一列有序时的偏差

若两列总积比相同但逐项不同，恰有一处降低。它的变化对应一个
严格介于零与总积分子之间的整数。其他变化要同时付出两位置分母。
-/

@[expose] public section
namespace Erdos677.SyncSwap
open Finset SyncPair SyncClear SyncFactors SyncRemainder SyncPrice SyncTotal
open QuotientSquare (gap)

variable {S : Finset ℕ} {Z t X : ℕ → ℕ} {d i j A B : ℕ}

lemma multiple (hl : legal S Z t d) (hi : i ∈ S) : t i ∣ other S Z d i :=
  ((maximum_iff.mp hl i hi).trans (Nat.gcd_dvd_right _ _))

lemma term (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d)
    (hr : reads S Z t X d) (he : ratio S Z d A B) (hi : i ∈ S) :
    mass (Z i) d ∣ gap A B d (Z i) * Nat.dist (Z i) (X i) := by
  have hu := SyncClear.single (hz i hi) (hl.1 i hi) (hr i hi).1 (hr i hi).2
  rw [← mul_assoc] at hu
  exact hu.trans (Nat.mul_dvd_mul
    ((Nat.mul_dvd_mul dvd_rfl (multiple hl hi)).trans (SyncRemainder.row hd he hi)) dvd_rfl)

theorem step (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d)
    (hr : reads S Z t X d) (he : ratio S Z d A B) (hj : j ∈ S)
    (hg : A * (Z j + d) < B * Z j) (hp : 0 < X j) (hx : X j < Z j) :
    ∃ h, 0 < h ∧ (h + A) * (Z j + d) < B * Z j ∧
      gap A B d (Z j) * (Z j - X j) = mass (Z j) d * h := by
  have hu := term hd hz hl hr he hj
  rw [Nat.dist_eq_sub_of_le_right hx.le] at hu
  obtain ⟨h,hh⟩ := hu
  have h₁ : 0 < gap A B d (Z j) := Nat.sub_pos_of_lt hg
  have h₂ := Nat.mul_pos h₁ (Nat.sub_pos_of_lt hx)
  rw [hh] at h₂
  refine ⟨h,Nat.pos_of_ne_zero (fun h₀ => by rw [h₀,mul_zero] at h₂; omega),?_,hh⟩
  have h₃ := Nat.mul_lt_mul_of_pos_left (show Z j - X j < Z j by omega) h₁
  rw [hh,mass,mul_comm (gap _ _ _ _)] at h₃
  have h₄ : h * (Z j + d) < gap A B d (Z j) := by
    rw [mul_assoc] at h₃
    rw [mul_comm]
    exact Nat.lt_of_mul_lt_mul_left h₃
  unfold gap at h₄
  rw [add_mul]
  omega

theorem escape (hd : 0 < d) (hz : ∀ i ∈ S, 0 < Z i) (hl : legal S Z t d)
    (hr : reads S Z t X d) (hi : i ∈ S) (hj : j ∈ S)
    (hv : 0 < X j) (ha : Z i < X i) (hb : X j < Z j) :
    mass (Z i) d * (Z j + d) * outside S Z d i j < d * d * (X i - Z i) := by
  have hn : i ≠ j := by rintro rfl; omega
  have hh := grid hz (show covers S Z t X d from ⟨hl.1,hr⟩) hi hj
  rw [Nat.dist_eq_sub_of_le ha.le,Nat.dist_eq_sub_of_le_right hb.le] at hh
  have hu : price Z t d i j ∣
      ((Z i).gcd d * other S Z d i) * ((Z j).gcd d * other S Z d j) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (multiple hl hi))
      (Nat.mul_dvd_mul dvd_rfl (multiple hl hj))
  have ht : mass (Z i) d * mass (Z j) d * outside S Z d i j ∣
      d * d * ((X i - Z i) * (Z j - X j)) := by
    rw [← scale Z d hi hj hn,mul_right_comm _ (outside S Z d i j)]
    exact Nat.mul_dvd_mul (hh.trans (Nat.mul_dvd_mul hu dvd_rfl)) dvd_rfl
  have hp := Nat.mul_pos (Nat.mul_pos hd hd) (Nat.sub_pos_of_lt ha)
  have hs := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hd hd)
    (Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb))) ht
  suffices (mass (Z i) d * (Z j + d) * outside S Z d i j) * Z j <
      d * d * (X i - Z i) * Z j from Nat.lt_of_mul_lt_mul_right this
  calc
    _ * Z j = mass (Z i) d * mass (Z j) d * outside S Z d i j := by unfold mass; ring
    _ ≤ _ := hs
    _ < _ := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp

theorem opposite (hx : ∀ i ∈ S, 0 < X i) (hz : ∀ i ∈ S, 0 < Z i)
    (hd : 0 < d) (hr : side S d X Z = side S d Z X) (hne : ∃ i ∈ S, Z i ≠ X i) :
    (∃ i ∈ S, Z i < X i) ∧ (∃ j ∈ S, X j < Z j) := by
  obtain ⟨l,hl,h⟩ := hne
  constructor
  · by_contra! hh
    exact (decrease hd hz hx hh ⟨l,hl,lt_of_le_of_ne (hh l hl) h.symm⟩).ne hr.symm
  · by_contra! hh
    exact (decrease hd hx hz hh ⟨l,hl,lt_of_le_of_ne (hh l hl) h⟩).ne hr

end Erdos677.SyncSwap
