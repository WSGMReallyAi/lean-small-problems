module

public import LeanSmallProblems.Erdos677.RayResidual

/-!
# 加权乘积差的任意阶交错界

对每一侧分别截断，通常不能直接比较两侧的余项。这里证明归一化余项随
底数单调，从而只要首项有序，任意两阶相邻截断都夹住精确差值。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Polynomial

def cutProd (x : ℤ) (s : List ℤ) := (s.map fun z ↦ x - z).prod

/-- 只保留至多 n 个偏移的项。 -/
def cut (x : ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 1
  | _ :: s, 0 => x ^ (s.length + 1)
  | z :: s, n + 1 => x * cut x s (n + 1) - z * cut x s n

def cutError (x : ℤ) (s : List ℤ) (n : ℕ) :=
  (-1 : ℤ) ^ n * (cut x s n - cutProd x s)

variable {x y a b : ℤ} {s : List ℤ}

theorem cut_zero (x : ℤ) (s : List ℤ) : cut x s 0 = x ^ s.length := by
  cases s <;> simp [cut]

theorem cutError_step (x z : ℤ) (s : List ℤ) (n : ℕ) :
    cutError x (z :: s) (n + 1) =
      x * cutError x s (n + 1) + z * cutError x s n := by
  simp only [cutError,cut,cutProd,List.map_cons,List.prod_cons,pow_succ]
  ring

private theorem cutProd_cross (hy : 0 < y) (hp : y ≤ x)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ y) :
    0 ≤ cutProd y s ∧ cutProd y s ≤ y ^ s.length ∧
      x ^ s.length * cutProd y s ≤ y ^ s.length * cutProd x s := by
  have hx := hy.trans_le hp
  induction s with
  | nil => simp [cutProd]
  | cons z s ih =>
    obtain ⟨hz,hle⟩ := hs z (List.mem_cons_self ..)
    obtain ⟨h₀,h₁,h₂⟩ := ih fun w hw ↦ hs w (List.mem_cons_of_mem _ hw)
    have h₃ : 0 ≤ y - z := sub_nonneg.mpr hle
    have h₄ : x * (y-z) ≤ y * (x-z) := by nlinarith only [mul_le_mul_of_nonneg_right hp hz]
    rw [List.length_cons,show cutProd y (z::s) = (y-z)*cutProd y s from rfl,
      show cutProd x (z::s) = (x-z)*cutProd x s from rfl,pow_succ',pow_succ']
    refine ⟨mul_nonneg h₃ h₀,mul_le_mul (by omega) h₁ h₀ hy.le,?_⟩
    rw [mul_mul_mul_comm x, mul_mul_mul_comm y]
    exact mul_le_mul h₄ h₂ (mul_nonneg (by positivity) h₀)
      (mul_nonneg hy.le (by omega))

/-- 归一化后的带符号余项随底数减小而增大。 -/
theorem cutError_cross (hy : 0 < y) (hp : y ≤ x)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ y) (n : ℕ) :
    0 ≤ cutError y s n ∧
    x ^ s.length * cutError y s n ≥ y ^ s.length * cutError x s n := by
  have hx := hy.trans_le hp
  induction s generalizing n with
  | nil => simp [cutError,cut,cutProd]
  | cons z s ih =>
    cases n with
    | zero =>
      obtain ⟨_,h₁,h₂⟩ := cutProd_cross hy hp hs
      simp only [cutError,pow_zero,one_mul,cut_zero]
      exact ⟨sub_nonneg.mpr h₁,by linear_combination h₂⟩
    | succ n =>
      have hz := (hs z (List.mem_cons_self ..)).1
      have hh := ih (fun w hw ↦ hs w (List.mem_cons_of_mem _ hw))
      obtain ⟨h₀,h₁⟩ := hh n
      obtain ⟨h₂,h₃⟩ := hh (n + 1)
      rw [List.length_cons,cutError_step,cutError_step,pow_succ,pow_succ]
      have hu := mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg hx.le s.length) h₀)
      refine ⟨add_nonneg (mul_nonneg hy.le h₂) (mul_nonneg hz h₀),?_⟩
      linear_combination (x*y) * h₃ + (z*y) * h₁ + z * hu

theorem cutError_weighted (hy : 0 < y) (hp : y ≤ x)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ y) (ha : 0 ≤ a)
    (hw : a * x ^ s.length ≤ b * y ^ s.length) (n : ℕ) :
    a * cutError x s n ≤ b * cutError y s n := by
  obtain ⟨hn,he⟩ := cutError_cross hy hp hs n
  apply le_of_mul_le_mul_left _ (pow_pos hy s.length)
  linear_combination a * he + cutError y s n * hw

/-- 相邻奇偶截断夹住加权真实值。 -/
theorem cut_bounds (hy : 0 < y) (hp : y ≤ x)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ y) (ha : 0 ≤ a)
    (hw : a * x ^ s.length ≤ b * y ^ s.length) (n : ℕ) :
    b * cut y s (2 * n + 1) - a * cut x s (2 * n + 1) ≤
      b * cutProd y s - a * cutProd x s ∧
    b * cutProd y s - a * cutProd x s ≤ b * cut y s (2 * n) - a * cut x s (2 * n) := by
  have h₀ := cutError_weighted hy hp hs ha hw (2 * n)
  have h₁ := cutError_weighted hy hp hs ha hw (2 * n + 1)
  simp only [cutError,pow_succ,pow_mul] at h₀ h₁
  constructor
  · linear_combination h₁
  · linear_combination h₀

/-- 任意次数的有符号截断，既适用于低阶，也允许截断至完整多项式。 -/
theorem cut_signed (hy : 0 < y) (hp : y ≤ x)
    (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ y) (ha : 0 ≤ a)
    (hw : a * x ^ s.length ≤ b * y ^ s.length) (n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * (b * cut y s n - a * cut x s n -
      (b * cutProd y s - a * cutProd x s)) := by
  have h := cutError_weighted hy hp hs ha hw n
  unfold cutError at h
  linear_combination h

end Erdos677.Ray
