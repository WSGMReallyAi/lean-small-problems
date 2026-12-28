module

public import LeanSmallProblems.Erdos677.Period

/-!
# 固定长度和平移时的有符号计数差

同一函数在小层计算两段损耗的指数差，在高层记录单侧标签。
正负区域各为一个同宽的剩余类区间。
-/

@[expose] public section
namespace Erdos677.ShiftPulse

variable {a b n k d q : ℕ}

def cnt (n k q : ℕ) := (n+k)/q - n/q

def diff (n k d q : ℕ) : ℤ := (cnt (n+d) k q : ℤ) - cnt n k q

def width (k d q : ℕ) := min (min (k%q) (d%q)) (q - max (k%q) (d%q))

def start (k d q : ℕ) := q - (k%q + d%q)

def stop (k d q : ℕ) := q - min (k%q) (d%q)

theorem read (n k : ℕ) (hq : 0 < q) :
    cnt n k q = k/q + if q ≤ n%q + k%q then 1 else 0 := by
  unfold cnt
  rw [Nat.add_div hq]
  rw [add_assoc,Nat.add_sub_cancel_left]

theorem signed (n k d : ℕ) (hq : 0 < q) :
    diff n k d q =
    (if q ≤ (n+d)%q + k%q then 1 else 0) - (if q ≤ n%q + k%q then 1 else 0 : ℤ) := by
  rw [diff,read _ _ hq,read _ _ hq]
  split_ifs <;> omega

theorem unit (n k d : ℕ) (hq : 0 < q) : -1 ≤ diff n k d q ∧ diff n k d q ≤ 1 := by
  rw [signed _ _ _ hq]
  split_ifs <;> omega

theorem congr (h : a ≡ b [MOD q]) (k d : ℕ) (hq : 0 < q) :
    diff a k d q = diff b k d q := by
  have hd := h.add_right d
  unfold Nat.ModEq at h hd
  rw [signed _ _ _ hq,signed _ _ _ hq,hd,h]

theorem zero (n : ℕ) (hq : 0 < q) (h : q ∣ k ∨ q ∣ d) : diff n k d q = 0 := by
  rw [signed _ _ _ hq]
  rcases h with h|h
  · simp [Nat.mod_eq_zero_of_dvd h,(Nat.mod_lt _ hq).not_ge]
  · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,add_zero,Nat.mod_mod,sub_self]

theorem widths (k d : ℕ) (hq : 0 < q) :
    start k d q + width k d q ≤ q ∧ stop k d q + width k d q ≤ q ∧
    2 * width k d q ≤ q ∧ (0 < width k d q ↔ ¬ q ∣ k ∧ ¬ q ∣ d) := by
  have := Nat.mod_lt k hq
  have := Nat.mod_lt d hq
  unfold start stop width
  simp only [Nat.dvd_iff_mod_eq_zero]
  omega

theorem zones (n k d : ℕ) (hq : 0 < q) :
    (diff n k d q = 1 ↔ start k d q ≤ n%q ∧ n%q < start k d q + width k d q) ∧
    (diff n k d q = -1 ↔ stop k d q ≤ n%q ∧ n%q < stop k d q + width k d q) := by
  have := Nat.mod_lt n hq
  have := Nat.mod_lt k hq
  have := Nat.mod_lt d hq
  have hh : (n+d)%q = if n%q+d%q < q then n%q+d%q else n%q+d%q-q := by
    rw [Nat.add_mod]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [signed _ _ _ hq,hh]
  unfold width start stop
  split_ifs <;> omega

theorem loss_read (n d : ℕ) (hq : 0 < q) (hk : q ≤ k) :
    diff n k d q = (Period.extra (n+d) k q : ℤ) - Period.extra n k q := by
  have h (a : ℕ) : 1 ≤ cnt a k q := by
    rw [read _ _ hq]
    have := Nat.div_pos hk hq
    omega
  have := h n
  have := h (n+d)
  unfold diff Period.extra cnt at *
  omega

end Erdos677.ShiftPulse
