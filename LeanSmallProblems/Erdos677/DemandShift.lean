module

public import LeanSmallProblems.Erdos677.EscapeClock

/-!
# 从间距预测位移，允许预测落在晚段之外
-/

@[expose] public section
namespace Erdos677.DemandShift
open Finset EscapeClock

variable {x k d q i : ℕ}

def offset (k d q : ℕ) :=
  if first (d - k) q < 2 * k then first (d - k) q else k

lemma unique (hi : 0 < i) (hu : i ≤ q) (hv : q ∣ x + i) : first x q = i := by
  have hq : 0 < q := by omega
  have he := first_le (by omega : x < x + i) hv
  have hp := first_pos x hq
  by_contra h
  have hd := Nat.dvd_sub hv (first_hit x hq)
  rw [Nat.add_sub_add_left] at hd
  have := Nat.le_of_dvd (by omega : 0 < i - first x q) hd
  omega

theorem predict (hd : k ≤ d) (hq : 2 * k ≤ q + 1)
    (hi : first x q ≤ k) (hj : first (x + d) q ≤ k) (hp : 0 < q) :
    first x q + offset k d q = k + first (x + d) q := by
  have hi' := first_pos x hp
  have hj' := first_pos (x + d) hp
  have h := Nat.dvd_sub (first_hit (x + d) hp) (first_hit x hp)
  rw [show x + d + first (x + d) q - (x + first x q) =
      d - k + (k + first (x + d) q - first x q) by omega] at h
  have ht := unique (by omega) (by omega) h
  rw [offset,ht,ite_eq_left (by omega)]
  omega

theorem range_offset (hk : 0 < k) (hp : 0 < q) (d : ℕ) :
    0 < offset k d q ∧ offset k d q < 2 * k := by
  have := first_pos (d - k) hp
  unfold offset
  split <;> omega

def debit (k d x q : ℕ) :=
  if first x q ≤ k then
    if 2 * k ≤ q + 1 then first x q + offset k d q - 1 else 1
  else 0

def credit (k y q : ℕ) :=
  if first y q ≤ k then
    if 2 * k ≤ q + 1 then first y q + k - 1 else 1
  else 0

def delta (k d x q : ℕ) : ℤ := (credit k (x + d) q : ℤ) - debit k d x q

theorem cancel (hd : k ≤ d) (hp : 0 < q)
    (hi : first x q ≤ k) (hj : first (x + d) q ≤ k) :
    delta k d x q = 0 := by
  rw [delta,credit,debit,ite_eq_left hi,ite_eq_left hj]
  split
  · rename_i h
    have := predict hd h hi hj hp
    omega
  · simp

theorem direction (hk : 0 < k) (hd : k ≤ d) (hp : 0 < q) :
    (delta k d x q < 0 ↔ first x q ≤ k ∧ k < first (x + d) q) ∧
    (0 < delta k d x q ↔ first (x + d) q ≤ k ∧ k < first x q) ∧
    |delta k d x q| ≤ 3 * (k : ℤ) - 2 := by
  simp only [abs_le]
  have := first_pos x hp
  have := first_pos (x + d) hp
  have := range_offset hk hp d
  by_cases hi : first x q ≤ k
  · by_cases hj : first (x + d) q ≤ k
    · rw [cancel hd hp hi hj]
      omega
    rw [delta,credit,debit,ite_eq_left hi,ite_eq_right hj]
    split <;> omega
  rw [delta,credit,debit,ite_eq_right hi]
  split_ifs <;> omega

end Erdos677.DemandShift
