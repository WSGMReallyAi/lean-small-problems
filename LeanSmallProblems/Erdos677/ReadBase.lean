module

public import LeanSmallProblems.Erdos677.JetExact
public import LeanSmallProblems.Erdos677.PascalPeak
public import LeanSmallProblems.Erdos677.ShiftLevels

/-!
# 连续节点上的整数插值

从右端往左编号，节点为 0 至 n，实际项为 t-i。只用 Pascal 三角和整数和式。
-/

@[expose] public section
namespace Erdos677.ReadBase
open Finset

def coeff (n t i : ℕ) : ℤ :=
  ∑ h ∈ range (n + 1), (-1 : ℤ) ^ (h - i) * t.choose h * h.choose i

def read (n t : ℕ) (u : ℕ → ℤ) : ℤ := ∑ i ∈ range (n + 1), coeff n t i * u i

variable {n t i j : ℕ}

lemma trim (f : ℕ → ℤ) (hi : i ≤ n) (h : ∀ k < i, f k = 0) :
    ∑ k ∈ range (n + 1), f k = ∑ k ∈ range (n - i + 1), f (i + k) := by
  have ht : ∑ k ∈ range i, f k = 0 := sum_eq_zero fun _ hk => h _ (mem_range.mp hk)
  rw [show n + 1 = i + (n - i + 1) by omega, sum_range_add,ht,zero_add]

lemma collapse (hi : i ≤ n) :
    coeff n t i = t.choose i *
      ∑ k ∈ range (n - i + 1), (-1 : ℤ)^k * (t - i).choose k := by
  unfold coeff
  rw [trim _ hi (by intro k hk; simp [Nat.choose_eq_zero_of_lt hk]),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,← Nat.cast_mul,Nat.choose_mul (Nat.le_add_right i k), Nat.add_sub_cancel_left,
    Nat.cast_mul]
  ring

theorem formula (hi : i ≤ n) (ht : n < t) :
    coeff n t i = (-1 : ℤ) ^ (n-i) * t.choose i * (t-i-1).choose (n-i) := by
  rw [collapse hi,show t-i = (t-i-1) + 1 by omega, Int.alternating_sum_range_choose_eq_choose,
    Nat.add_sub_cancel]
  ring

lemma delta (ht : t ≤ n) (hi : i ≤ n) :
    coeff n t i = if t = i then 1 else 0 := by
  rcases lt_trichotomy t i with h|h|h
  · simp [collapse hi,Nat.choose_eq_zero_of_lt h,h.ne]
  · subst t
    rw [collapse hi, Nat.sub_self, Nat.choose_self]
    simp [sum_range_succ',Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  · rw [collapse hi,show t-i = (t-i-1) + 1 by omega, Int.alternating_sum_range_choose_eq_choose,
      Nat.choose_eq_zero_of_lt (by omega : t-i-1 < n-i)]
    simp [h.ne']

lemma row (ht : t ≤ n) (_hi : i ≤ n) :
    ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (t-j) * t.choose j * j.choose i =
      if t = i then 1 else 0 := by
  by_cases he : t < i
  · rw [ite_eq_right he.ne]
    apply sum_eq_zero
    intro j _
    rcases le_or_gt j t with h|h
    · simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt h he)]
    · simp [Nat.choose_eq_zero_of_lt h]
  have h := le_of_not_gt he
  have hs := sum_subset (s₁ := range (t + 1)) (s₂ := range (n + 1))
    (f := fun j => (-1 : ℤ) ^ (t-j) * t.choose j * j.choose i)
    (range_mono (Nat.succ_le_succ ht)) (by
      intro j _ hj
      have hh : t < j := by simp at hj; omega
      simp [Nat.choose_eq_zero_of_lt hh])
  rw [← hs,trim _ h (by intro j hj; simp [Nat.choose_eq_zero_of_lt hj])]
  have hu : ∑ j ∈ range (t-i+1), (-1 : ℤ)^(t-(i+j)) *
      t.choose (i+j) * (i+j).choose i =
      (t.choose i : ℤ) * ∑ j ∈ range (t-i+1), (-1 : ℤ)^j * (t-i).choose j := by
    rw [mul_sum,← sum_range_reflect (fun j => (t.choose i : ℤ) *
      ((-1 : ℤ)^j * (t-i).choose j)) (t-i+1)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [mul_assoc,← Nat.cast_mul,Nat.choose_mul (Nat.le_add_right i j),Nat.add_sub_cancel_left,
      Nat.cast_mul,show t-i+1-1-j = t-i-j by omega,show t-(i+j) = t-i-j by omega,
      Nat.choose_symm (by omega : j ≤ t-i)]
    ring
  rw [hu,Int.alternating_sum_range_choose]
  by_cases hh : t = i
  · subst t; simp
  · simp [hh,show t-i ≠ 0 by omega]

theorem moment (t : ℕ) (hi : i ≤ n) :
    read n t (fun j => j.choose i) = t.choose i := by
  unfold read coeff
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ h ∈ range (n+1), (t.choose h : ℤ) *
        ∑ j ∈ range (n+1), (-1 : ℤ)^(h-j) * h.choose j * j.choose i := by
      apply sum_congr rfl
      intro h _
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      refine (sum_congr rfl (fun h hh => congrArg ((t.choose h : ℤ) * ·)
        (row (Nat.le_of_lt_succ (mem_range.mp hh)) hi))).trans ?_
      simp [mul_ite, mem_range,hi]

theorem unit (n t : ℕ) : ∑ i ∈ range (n + 1), coeff n t i = 1 := by
  simpa [read] using moment t (Nat.zero_le n)

end Erdos677.ReadBase
