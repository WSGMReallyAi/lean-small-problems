module

public import LeanSmallProblems.Erdos677.ShiftMean
public import LeanSmallProblems.Erdos677.ParabolicWindow
public import LeanSmallProblems.Erdos677.PairedWindow

/-!
# 连续区间两对乘积相等时的禁止间隔

在四个中心的平方处比较同一列偏移。高处的交叉分差不能是整数。
-/

@[expose] public section
namespace Erdos677.ShiftSquares
open Finset PairedWindow
noncomputable section

variable {k a b m n : ℕ} {x y r t C W : ℝ}

def off (k i : ℕ) : ℝ := (2 * (i : ℝ) - (k + 1)) ^ 2

theorem total (k : ℕ) :
    ∑ i ∈ Ioc 0 k, off k i = ((Ioc 0 k).card : ℝ) * (((k : ℝ) ^ 2 - 1) / 3) := by
  have h := ParabolicWindow.squares (Nat.zero_le k) (((k : ℝ) + 1) / 2)
  have hv (i : ℕ) : off k i = 4 * ((i : ℝ) - (k + 1) / 2) ^ 2 := by unfold off; ring
  simp only [hv,← mul_sum,h,Nat.card_Ioc,Nat.sub_zero,Nat.cast_zero]
  ring

theorem range_off (k i : ℕ) (hi : i ∈ Ioc 0 k) : 0 ≤ off k i ∧ off k i ≤ (k : ℝ) ^ 2 := by
  have h₁ : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Ioc.mp hi).1
  have h₂ : (i : ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hi).2
  unfold off
  exact ⟨sq_nonneg _,sq_le_sq' (by linarith) (by linarith)⟩

theorem identity (n k : ℕ) (hm : x = 2 * n + k + 1) :
    (∏ i ∈ Ioc 0 k, (x ^ 2 - off k i)) = 4 ^ k * (prodI n k : ℝ) ^ 2 := by
  have hv (i : ℕ) (hi : i ∈ Ioc 0 k) : x ^ 2 - off k i = 4 * (pair n k i : ℝ) := by
    unfold pair off
    rw [hm,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by
      have := (mem_Ioc.mp hi).2; omega : i ≤ k + 1)]
    push_cast
    ring
  rw [prod_congr rfl hv,prod_mul_distrib,prod_const,Nat.card_Ioc,Nat.sub_zero,
    ← Nat.cast_prod,square_product,Nat.cast_pow]

theorem balance (hp : prodI m k * prodI a k = prodI n k * prodI b k)
    (hx : x = 2 * m + k + 1) (hy : y = 2 * a + k + 1)
    (hr : r = 2 * n + k + 1) (ht : t = 2 * b + k + 1) :
    (∏ i ∈ Ioc 0 k, ((x ^ 2 - off k i) * (y ^ 2 - off k i))) =
      ∏ i ∈ Ioc 0 k, ((r ^ 2 - off k i) * (t ^ 2 - off k i)) := by
  rw [prod_mul_distrib,prod_mul_distrib,identity m k hx,identity a k hy,
    identity n k hr,identity b k ht]
  have he : (prodI m k : ℝ) * prodI a k = (prodI n k : ℝ) * prodI b k := by exact_mod_cast hp
  rw [mul_mul_mul_comm,mul_mul_mul_comm (4 ^ k) ((prodI n k : ℝ) ^ 2),← mul_pow,← mul_pow,he]
  ring

theorem interval (hk : 3 ≤ k) (hx : 2 * (k : ℝ) ^ 2 ≤ x) (hy : 2 * (k : ℝ) ^ 2 ≤ y)
    (hr : (k : ℝ) < r) (ht : (k : ℝ) < t) (hc : 0 < C)
    (hd : ∀ u : ℝ, (x ^ 2 - u) * (y ^ 2 - u) - (r ^ 2 - u) * (t ^ 2 - u) = C * (W - u))
    (he : (∏ i ∈ Ioc 0 k, ((x ^ 2 - off k i) * (y ^ 2 - off k i))) =
      ∏ i ∈ Ioc 0 k, ((r ^ 2 - off k i) * (t ^ 2 - off k i))) :
    (k : ℝ) ^ 2 - 1 < 3 * W ∧ 3 * W < (k : ℝ) ^ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hh : ∃ i ∈ Ioc 0 k, off k i ≠ ((k : ℝ) ^ 2 - 1) / 3 := by
    refine ⟨1,mem_Ioc.mpr (by omega),?_⟩
    unfold off
    push_cast
    nlinarith [mul_pos (show 0 < (k : ℝ) - 2 by linarith) (show 0 < (k : ℝ) - 1 by linarith)]
  have high (z : ℝ) (hz : 2 * (k : ℝ) ^ 2 ≤ z) : 4 * ((k : ℝ) ^ 2) ^ 2 ≤ z ^ 2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hz 2]
  obtain ⟨h₁,h₂⟩ := ShiftMean.squeeze hT (range_off k) (total k)
    ⟨by linarith,by linarith⟩ hh (high _ hx) (high _ hy)
    (pow_lt_pow_left₀ hr (by positivity) (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)) hc (fun i _ => hd (off k i)) he
  refine ⟨by linarith only [h₁],?_⟩
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (k : ℝ))
  linarith only [h₂]

/-- 同一间距的正起点 n 与反射起点 -a-k-1 不可能给出相同比值。
两个参考区间 (a,a+k] 与 (b,b+k] 允许任意重叠。 -/
theorem forbid {d : ℕ} (hk : 3 ≤ k) (hd : d = a + b + k + 1)
    (ha : 2 * k ^ 2 ≤ 2 * a + k + 1) (n : ℕ) :
    prodI (n + d) k * prodI a k ≠ prodI n k * prodI b k := by
  intro hp
  let X : ℝ := 2 * (n : ℝ) + d + k + 1
  let h : ℝ := (b : ℝ) - a
  have hd' : (d : ℝ) = a + (b : ℝ) + k + 1 := by exact_mod_cast hd
  have ha' : 2 * (k : ℝ) ^ 2 ≤ 2 * a + k + 1 := by exact_mod_cast ha
  have hx : 2 * (k : ℝ) ^ 2 ≤ X + d := by
    unfold X
    linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) k]
  have hy : 2 * (k : ℝ) ^ 2 ≤ d - h := by unfold h; linarith
  have hr : (k : ℝ) < X - d := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : (k : ℝ) < d + h := by unfold h; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hc : 0 < 4 * (d : ℝ) * (X - h) := by
    have hv : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hw : 0 < X - h := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity
  have he := balance (x := X + d) (y := d - h) (r := X - d) (t := d + h) hp
    (by unfold X; push_cast; ring) (by unfold h; linarith)
    (by unfold X; ring) (by unfold h; linarith)
  obtain ⟨h₁,h₂⟩ := interval (W := (d : ℝ) ^ 2 - h * X) hk hx hy hr ht hc (fun u => by ring) he
  unfold h X at h₁ h₂
  have hv : (k : ℤ) ^ 2 - 1 < 3 * ((d : ℤ) ^ 2 -
      ((b : ℤ) - a) * (2 * (n : ℤ) + d + k + 1)) := by exact_mod_cast h₁
  have hw : 3 * ((d : ℤ) ^ 2 -
      ((b : ℤ) - a) * (2 * (n : ℤ) + d + k + 1)) < (k : ℤ) ^ 2 := by exact_mod_cast h₂
  omega

end
end Erdos677.ShiftSquares
