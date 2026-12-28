module

public import LeanSmallProblems.Erdos677.PacketScales

/-!
# 固定最小公倍数后，从命中位置和周期系数恢复任意精度

在剩余环中做运算。将命中项除掉最高幂后，剩下的方程为
x ∏ (1 + g cᵢ x) = a，其中 g 幂零。每步增加一份 g 的精度。
见 notes/erdos677-translates.md。
-/

@[expose] public section
namespace Erdos677.HitRecovery
open Finset
variable {ι R : Type*} [CommRing R] (s : Finset ι) (c : ι → R) (g : R)

def tail (x : R) := ∏ i ∈ s, (1 + g * c i * x)

theorem slope (x y : R) :
    ∃ t : R, x * tail s c g x - y * tail s c g y = (x-y) * (1+g*t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [tail]⟩
  | @insert i s hi ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + (1+g*t) * c i * x + c i * y * tail s c g y, ?_⟩
    simp only [tail, prod_insert hi] at *
    linear_combination (1+g*c i*x) * ht

/-- 一步迭代不需要除法。起点可任取，这里统一从零开始。 -/
def read (a : R) : ℕ → R
  | 0 => 0
  | n+1 => let x := read a n
           x + (a - x * tail s c g x)

theorem precision {x a : R} (hx : x * tail s c g x = a) (n : ℕ) :
    g ^ n ∣ read s c g a n - x := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨t, ht⟩ := slope s c g (read s c g a n) x
    refine ⟨-d*t, ?_⟩
    rw [read, pow_succ]
    linear_combination -ht - hx - g*t*hd

theorem recover {x a : R} (hx : x * tail s c g x = a) {n : ℕ} (hn : g ^ n = 0) :
    read s c g a n = x := by
  have h := precision s c g hx n
  rwa [hn, zero_dvd_iff, sub_eq_zero] at h

theorem solve (a : R) {n : ℕ} (hn : g ^ n = 0) :
    read s c g a n * tail s c g (read s c g a n) = a := by
  have step : ∀ j, g^j ∣ read s c g a j * tail s c g (read s c g a j) - a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨t, ht⟩ := slope s c g (read s c g a (j+1)) (read s c g a j)
      have heq : read s c g a (j+1) - read s c g a j = -(g^j*d) := by
        rw [read]
        linear_combination -hd
      refine ⟨-d*t, ?_⟩
      rw [pow_succ]
      linear_combination ht + hd + (1+g*t)*heq
  have h := step n
  rwa [hn, zero_dvd_iff, sub_eq_zero] at h

theorem comparison {κ : Type*} (s' : Finset κ) (c' : κ → R)
    {x y A B : R} (hx : IsUnit x) (hB : IsUnit B)
    (he : A * (x * tail s c g x) = B * (y * tail s' c' g y))
    {n : ℕ} (hn : g ^ n = 0) :
    x = y ↔ A * tail s c g x = B * tail s' c' g x := by
  constructor
  · rintro rfl
    apply hx.mul_left_cancel
    linear_combination he
  · intro h
    have hk : x * tail s' c' g x = y * tail s' c' g y := by
      apply hB.mul_left_cancel
      linear_combination he - x*h
    exact (recover s' c' g hk hn).symm.trans (recover s' c' g rfl hn)

theorem second_order (x : R) (hg : g ^ 2 = 0) :
    tail s c g x = 1 + g * x * ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tail]
  | @insert i s hi ih =>
    unfold tail at *
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination (c i * x^2 * ∑ j ∈ s, c j) * hg

end Erdos677.HitRecovery
