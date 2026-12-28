module

public import LeanSmallProblems.Erdos677.JointLattice

/-!
# 在任意满秩格的平移中筛去额外素数

伴随矩阵将两个方向同时变为步长为行列式的坐标轴。
只筛不整除行列式的素数，保留整个格陪集。
-/

@[expose] public section
namespace Erdos677.JointCoset
open Finset

def point (x a b : ℤ) (i j : ℕ) : ℤ := x + a * i + b * j

theorem back {a b c d : ℤ} {Q : ℕ} (hd : a * d - b * c = Q)
    (x y r s : ℤ) (i j : ℕ) :
    d * (point x a b i j + r) - b * (point y c d i j + s) =
      (d * (x + r) - b * (y + s)) + (Q : ℤ) * i ∧
    a * (point y c d i j + s) - c * (point x a b i j + r) =
      (a * (y + s) - c * (x + r)) + (Q : ℤ) * j := by
  unfold point
  constructor
  · linear_combination (i : ℤ) * hd
  · linear_combination (j : ℤ) * hd

theorem mem {a b c d : ℤ} {Λ : Submodule ℤ (ℤ × ℤ)}
    (h₁ : (a, c) ∈ Λ) (h₂ : (b, d) ∈ Λ) (x y : ℤ) (i j : ℕ) :
    (point x a b i j - x, point y c d i j - y) ∈ Λ := by
  have he : (point x a b i j - x, point y c d i j - y) =
      (i : ℤ) • (a, c) + (j : ℤ) • (b, d) := by
    ext <;> simp [point] <;> ring
  rw [he]
  exact Λ.add_mem (Λ.smul_mem _ h₁) (Λ.smul_mem _ h₂)

theorem simultaneous {ι : Type*} (T : Finset ι) (r s : ι → ℤ)
    {Q S P M : ℕ} {a b c d : ℤ} {Λ : Submodule ℤ (ℤ × ℤ)}
    (h₁ : (a, c) ∈ Λ) (h₂ : (b, d) ∈ Λ) (x y : ℤ) (hd : a * d - b * c = Q)
    (hq : 0 < Q) (hs : 1 < S)
    (hm : ∀ z ∈ T, ∀ i : ℕ, i < S →
      (d * (x + r z) - b * (y + s z) + (Q : ℤ) * i).natAbs ≤ M)
    (hsize : T.card * JointAvoid.budget P S M < S * S) :
    ∃ i < S, ∃ j < S,
      (point x a b i j - x, point y c d i j - y) ∈ Λ ∧
      ∀ z ∈ T, ∀ p : ℕ, P < p → p.Prime → p.Coprime Q →
        ¬((p : ℤ) ∣ point x a b i j + r z ∧ (p : ℤ) ∣ point y c d i j + s z) := by
  obtain ⟨i, hi, j, hj, h⟩ := JointAvoid.simultaneous T
    (fun z ↦ d * (x + r z) - b * (y + s z)) (fun z ↦ a * (y + s z) - c * (x + r z))
    hq hs hm hsize
  refine ⟨i, hi, j, hj, mem h₁ h₂ x y i j, ?_⟩
  rintro z hz p hP hp hc ⟨hx, hy⟩
  obtain ⟨h₃, h₄⟩ := back hd x y (r z) (s z) i j
  apply h z hz p hP hp hc
  rw [← h₃, ← h₄]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _),
    dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)⟩

end Erdos677.JointCoset
