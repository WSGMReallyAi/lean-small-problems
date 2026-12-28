module

public import LeanSmallProblems.Erdos677.QuotientBudget

/-!
# 任意整数节点上的连续积插值

xs 存放自变量减去各插值节点所得的有符号距离。节点可以重复，
也可以分居两个区间。差商递推从第一个被拆开的线性因子切开。
-/

@[expose] public section
namespace Erdos677.QuotientJet
open Finset QuotientBudget
open scoped Nat

def block (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => block a k * (a + k + 1)

theorem at_nat (a k : ℕ) : block a k = prodI a k := by
  induction k with
  | zero => simp [block,prodI]
  | succ k ih => rw [block,prodI,ih]; push_cast; ring

theorem first (a : ℤ) (k : ℕ) : block a (k + 1) = (a + 1) * block (a + 1) k := by
  induction k with
  | zero => simp [block]
  | succ k ih => rw [block,ih,block]; push_cast; ring

theorem poch (a : ℤ) (k : ℕ) :
    block a k = (ascPochhammer ℕ k).smeval (a+1) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [ascPochhammer_succ_right,Polynomial.smeval_mul,block,ih]
    simp only [Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast,pow_one]
    ring

theorem factorial (a : ℤ) (k : ℕ) : (k ! : ℤ) ∣ block a k := by
  rw [poch,← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem telescope (a x : ℤ) (k : ℕ) :
    block a k = block (a - x) k + x *
      ∑ i ∈ range k, block (a - x) i * block (a + i + 1) (k - 1 - i) := by
  induction k generalizing a with
  | zero => simp [block]
  | succ k ih =>
    rw [first,first (a - x),sum_range_succ',ih (a + 1)]
    simp only [Nat.cast_zero,add_zero,show block (a - x) 0 = 1 by rfl,Nat.succ_sub_one,one_mul,
      Nat.sub_zero]
    have hs (i : ℕ) : block (a - x) (i+1) * block (a + ((i+1 : ℕ) : ℤ) + 1) (k-(i+1)) =
        (a-x+1) * (block (a+1-x) i * block (a+1+i+1) (k-1-i)) := by
      rw [show k - (i+1) = k - 1 - i by omega,first,show a - x + 1 = a + 1 - x by ring]
      push_cast
      rw [show a + (i + 1 : ℤ) + 1 = a + 1 + i + 1 by ring]
      ring
    rw [sum_congr rfl (fun i _ => hs i),← mul_sum,show a - x + 1 = a + 1 - x by ring]
    conv_rhs => rw [ih (a + 1)]
    ring

def tail (a : ℤ) (k : ℕ) : List ℤ → ℤ
  | [] => block a k
  | x :: xs => ∑ i ∈ range k, block (a - x) i * tail (a + i + 1) (k - 1 - i) xs

def sample (a : ℤ) (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => block (a - x) k + x *
      ∑ i ∈ range k, block (a - x) i * sample (a + i + 1) (k - 1 - i) xs

theorem exact (a : ℤ) (k : ℕ) (xs : List ℤ) :
    block a k = sample a k xs + xs.prod * tail a k xs := by
  induction xs generalizing a k with
  | nil => simp [sample,tail]
  | cons x xs ih =>
    rw [sample,tail,List.prod_cons,telescope a x]
    rw [sum_congr rfl (fun i _ => congrArg (block (a - x) i * ·) (ih (a + i + 1) (k - 1 - i)))]
    simp only [mul_add,sum_add_distrib]
    rw [show (∑ i ∈ range k, block (a - x) i *
        (xs.prod * tail (a + i + 1) (k - 1 - i) xs)) = xs.prod *
        ∑ i ∈ range k, block (a - x) i * tail (a + i + 1) (k - 1 - i) xs by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    ring

theorem charge (a : ℤ) (k : ℕ) (xs : List ℤ) :
    (k ! : ℤ) ∣ scale k xs.length * tail a k xs := by
  induction xs generalizing k a with
  | nil => simpa [scale,tail] using factorial a k
  | cons x xs ih =>
    rw [List.length_cons,tail,mul_sum]
    apply Finset.dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    let j := k - 1 - i
    have hs := QuotientBudget.split (show k = i + 1 + j by unfold j; omega) xs.length
    have hc : (0 : ℤ) < scale j xs.length := by exact_mod_cast pos _ _
    apply Int.dvd_of_mul_dvd_mul_left hc.ne'
    have hd : (scale j xs.length : ℤ) * k ! ∣
        (scale k (xs.length + 1) : ℤ) * i ! * j ! := by rw [mul_comm]; exact_mod_cast hs
    apply hd.trans
    have hh := mul_dvd_mul (factorial (a - x) i) (ih (a + i + 1) j)
    rw [mul_assoc]
    convert mul_dvd_mul_left (scale k (xs.length + 1) : ℤ) hh using 1
    unfold j
    ring

theorem test (a : ℤ) (k : ℕ) (xs : List ℤ) :
    (k ! : ℤ) * xs.prod ∣ scale k xs.length * (block a k - sample a k xs) := by
  rw [exact a k xs,add_sub_cancel_left,mul_left_comm,mul_comm (k ! : ℤ)]
  exact mul_dvd_mul_left xs.prod (charge _ _ _)

end Erdos677.QuotientJet
