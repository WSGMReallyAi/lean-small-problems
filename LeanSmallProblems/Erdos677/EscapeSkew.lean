module

public import Mathlib

/-!
# 奇数平方的三阶中心矩

用于排除把长度 2l 的中心多项式经二次代入降到长度 l 的可能性。
下标从 0 开始。采用三倍中心化以保留整数恒等式。
-/

@[expose] public section
namespace Erdos677.EscapeSkew
open Finset

def square (i : ℕ) : ℤ := (2 * (i : ℤ) + 1)^2

def shift (l : ℤ) := 4*l^2 - 1

def part (l x : ℤ) := 64*x *
  (-35*l^6 + 105*l^4*x^2 - 189*l^2*x^4 + 105*l^2*x^2 - 21*l^2 +
    135*x^6 - 189*x^4 + 105*x^2 - 16)

theorem mean (n : ℕ) :
    3 * ∑ i ∈ range n, square i = (n : ℤ) * shift n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold square shift
    push_cast
    ring

theorem partial_cube (l : ℤ) (n : ℕ) :
    35 * ∑ i ∈ range n, (3 * square i - shift l)^3 = part l n := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    unfold square shift part
    push_cast
    ring

theorem skew (n : ℕ) :
    35 * ∑ i ∈ range n, (3 * square i - shift n)^3 =
      256 * (n : ℤ) * (n-2 : ℤ) * (n-1 : ℤ) * (n+1 : ℤ) * (n+2 : ℤ) *
        (2*(n : ℤ)-1) * (2*(n : ℤ)+1) := by
  rw [partial_cube]
  unfold part
  ring

theorem positive {n : ℕ} (hn : 3 ≤ n) :
    0 < ∑ i ∈ range n, (3 * square i - shift n)^3 := by
  have ha : 0 < (n : ℤ) - 2 := by omega
  have hb : 0 < (n : ℤ) - 1 := by omega
  have hc : 0 < 2 * (n : ℤ) - 1 := by omega
  have hd : 0 < (n : ℤ) := by omega
  have hh := skew n
  have h₀ : 0 < 256 * (n : ℤ) * (n-2 : ℤ) * (n-1 : ℤ) * (n+1 : ℤ) * (n+2 : ℤ) *
      (2*(n : ℤ)-1) * (2*(n : ℤ)+1) := by positivity
  omega

end Erdos677.EscapeSkew
