module

public import LeanSmallProblems.Erdos677.ShiftChord
public import LeanSmallProblems.Erdos677.ShiftDescent
public import LeanSmallProblems.Erdos677.RatioGap

/-!
# 对齐反射根时的统一排除

四个中心中一个达到二次尺度、另一个达到该尺度的四分之一即可。
整数性、奇偶性和平方模三共同排除整个开区间。
-/

@[expose] public section
namespace Erdos677.ShiftBarrier
open Finset ShiftSquares ShiftDescent RatioGap Period
noncomputable section

variable {k a b d n : ℕ} {x y r t C W : ℝ}

theorem discrete {k a b d n : ℤ} (hd : d = a + b + k + 1)
    (hl : k ^ 2 - 1 < 3 * (d ^ 2 - (b - a) * (2 * n + d + k + 1)))
    (hu : 3 * (d ^ 2 - (b - a) * (2 * n + d + k + 1)) < k ^ 2 + 3) : False := by
  let w := d ^ 2 - (b - a) * (2 * n + d + k + 1)
  have he : 3 * w - k ^ 2 + 1 = 2 * (k ^ 2 + 3 * k + 2 +
      3 * a * (d + k + 1) - 3 * (b - a) * n) := by unfold w; rw [hd]; ring
  have hv : 3 * w = k ^ 2 + 1 := by unfold w at *; omega
  have h : k ^ 2 % 3 = (k % 3) ^ 2 % 3 := by rw [pow_two,Int.mul_emod,pow_two]
  have ht : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases ht with ht|ht|ht <;> rw [ht] at h <;> norm_num at h <;> omega

theorem bounds (hk : (3 : ℝ) ≤ k) (hx : 2 * (k : ℝ) ^ 2 + k + 1 ≤ x)
    (hy : 2 * (k : ℝ) ^ 2 + k + 1 ≤ 4 * y) :
    4 * ((k : ℝ) ^ 2) ^ 2 ≤ x ^ 2 - (k : ℝ) ^ 2 ∧
      ((k : ℝ) ^ 2) ^ 2 ≤ 4 * (y ^ 2 - (k : ℝ) ^ 2) := by
  have hp : 0 ≤ 2 * (k : ℝ) ^ 2 + k + 1 := by positivity
  have ht := mul_le_mul_of_nonneg_right hk (sq_nonneg (k : ℝ))
  constructor
  · linarith only [pow_le_pow_left₀ hp hx 2,ht,hk,sq_nonneg (k : ℝ)]
  · linarith only [pow_le_pow_left₀ hp hy 2,ht,hk,sq_nonneg (k : ℝ)]

theorem interval (hk : 3 ≤ k) (hx : 2 * (k : ℝ) ^ 2 + k + 1 ≤ x)
    (hy : 2 * (k : ℝ) ^ 2 + k + 1 ≤ 4 * y)
    (hr : (k : ℝ) < r) (ht : (k : ℝ) < t) (hc : 0 < C)
    (hd : ∀ u : ℝ, (x ^ 2 - u) * (y ^ 2 - u) - (r ^ 2 - u) * (t ^ 2 - u) = C * (W - u))
    (he : (∏ i ∈ Ioc 0 k, ((x ^ 2 - off k i) * (y ^ 2 - off k i))) =
      ∏ i ∈ Ioc 0 k, ((r ^ 2 - off k i) * (t ^ 2 - off k i))) :
    (k : ℝ) ^ 2 - 1 < 3 * W ∧ 3 * W < (k : ℝ) ^ 2 + 3 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hT : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hh : ∃ i ∈ Ioc 0 k, off k i ≠ ((k : ℝ) ^ 2 - 1) / 3 := by
    refine ⟨1,mem_Ioc.mpr (by omega),?_⟩
    unfold off
    push_cast
    nlinarith [mul_pos (show 0 < (k : ℝ) - 2 by linarith) (show 0 < (k : ℝ) - 1 by linarith)]
  obtain ⟨hx',hy'⟩ := bounds hk' hx hy
  exact ShiftChord.gap hT (range_off k) (total k) rfl hh hx' hy'
    (pow_lt_pow_left₀ hr (by positivity) (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ ht (by positivity) (by decide : 2 ≠ 0)) hc (fun i _ => hd (off k i)) he

theorem forbid {d : ℕ} (hk : 3 ≤ k) (hd : d = a + b + k + 1)
    (hg : k ^ 2 ≤ d) (ha : 2 * k ^ 2 + k + 1 ≤ 4 * (2 * a + k + 1)) (n : ℕ) :
    prodI (n + d) k * prodI a k ≠ prodI n k * prodI b k := by
  intro hp
  let X : ℝ := 2 * (n : ℝ) + d + k + 1
  let h : ℝ := (b : ℝ) - a
  have hd' : (d : ℝ) = a + (b : ℝ) + k + 1 := by exact_mod_cast hd
  have ha' : 2 * (k : ℝ) ^ 2 + k + 1 ≤ 4 * (2 * a + k + 1) := by exact_mod_cast ha
  have hg' : (k : ℝ) ^ 2 ≤ d := by exact_mod_cast hg
  have hx : 2 * (k : ℝ) ^ 2 + k + 1 ≤ X + d := by
    unfold X
    linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) k]
  have hy : 2 * (k : ℝ) ^ 2 + k + 1 ≤ 4 * (d - h) := by unfold h; linarith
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
      ((b : ℤ) - a) * (2 * (n : ℤ) + d + k + 1)) < (k : ℤ) ^ 2 + 3 := by exact_mod_cast h₂
  exact discrete (by exact_mod_cast hd) hv hw

/-- 若 d 已达二次尺度，则链接反例强迫右端更低的一对不相交反例。 -/
theorem reduce (hk : 3 ≤ k) (hd : d = a + b + k + 1) (hg : k ^ 2 ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k) (h : linked a k d n) :
    a + k ≤ b ∧ b < k ^ 2 ∧ lcmInterval b k = lcmInterval a k ∧
      8 * d < 5 * (2 * k ^ 2 + k + 1) := by
  obtain ⟨_,he,hr⟩ := (link_iff (by omega) hd).mp h
  have ha : 4 * (2 * a + k + 1) < 2 * k ^ 2 + k + 1 := by
    by_contra! h₀
    apply forbid hk hd hg h₀ n
    simp only [← recover,hc,he]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (loss n k) (lcmInterval n k),
      mul_comm (loss (n + d) k),← hr,mul_comm (loss b k)]
  have hk' : 3 * k ≤ k ^ 2 := by nlinarith
  have hab : a + k ≤ b := by omega
  have hh := center_le_four (by omega : 0 < k) hab (dvd_of_eq he.symm)
  unfold center at hh
  exact ⟨hab,by omega,he.symm,by omega⟩

theorem far (hk : 3 ≤ k) (hd : d = a + b + k + 1) (hg : 5 * (2 * k ^ 2 + k + 1) ≤ 8 * d)
    (hc : lcmInterval (n + d) k = lcmInterval n k) : ¬linked a k d n := by
  intro h
  exact (reduce hk hd (by omega) hc h).2.2.2.not_ge hg

theorem unlinked (hk : 3 ≤ k) (hd : d = a + b + k + 1) (hg : k ^ 2 ≤ d)
    (hl : ∀ i j, i + k ≤ j → j < k ^ 2 → lcmInterval j k ≠ lcmInterval i k)
    (hc : lcmInterval (n + d) k = lcmInterval n k) : ¬linked a k d n := by
  intro h
  obtain ⟨hab,hb,he,_⟩ := reduce hk hd hg hc h
  exact hl a b hab hb he

end
end Erdos677.ShiftBarrier
