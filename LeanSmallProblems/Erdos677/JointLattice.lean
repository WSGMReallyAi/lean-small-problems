module

public import LeanSmallProblems.Erdos677.JointAvoid

/-!
# 行列式为一的坐标变换下同时排除额外的共同素因子

两个方向可以取为相邻连分数收敛向量。这里保留有符号坐标和任意基点。
-/

@[expose] public section
namespace Erdos677.JointLattice
open Finset

def move (x a b : ℤ) (Q i j : ℕ) : ℤ :=
  x + (Q : ℤ) * (a * i + b * j)

theorem fixed (x a b : ℤ) (Q i j : ℕ) :
    move x a b Q i j ≡ x [ZMOD (Q : ℤ)] := by
  symm
  rw [Int.modEq_iff_dvd, move, add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem back {a b c d : ℤ} (hd : a * d - b * c = 1)
    (x y r s : ℤ) (Q i j : ℕ) :
    d * (move x a b Q i j + r) - b * (move y c d Q i j + s) =
      (d * (x + r) - b * (y + s)) + (Q : ℤ) * i ∧
    a * (move y c d Q i j + s) - c * (move x a b Q i j + r) =
      (a * (y + s) - c * (x + r)) + (Q : ℤ) * j := by
  unfold move
  constructor
  · linear_combination (Q : ℤ) * i * hd
  · linear_combination (Q : ℤ) * j * hd

/-- 全部平移格使用同一个点。方框内部的任何素数都无需预先列出。 -/
theorem simultaneous {ι : Type*} (T : Finset ι) (r s : ι → ℤ)
    {Q S P M : ℕ} {a b c d : ℤ} (x y : ℤ) (hd : a * d - b * c = 1)
    (hq : 0 < Q) (hs : 1 < S)
    (hm : ∀ z ∈ T, ∀ i : ℕ, i < S →
      (d * (x + r z) - b * (y + s z) + (Q : ℤ) * i).natAbs ≤ M)
    (hsize : T.card * JointAvoid.budget P S M < S * S) :
    ∃ i < S, ∃ j < S,
      move x a b Q i j ≡ x [ZMOD (Q : ℤ)] ∧ move y c d Q i j ≡ y [ZMOD (Q : ℤ)] ∧
      ∀ z ∈ T, ∀ p : ℕ, P < p → p.Prime → p.Coprime Q →
        ¬((p : ℤ) ∣ move x a b Q i j + r z ∧ (p : ℤ) ∣ move y c d Q i j + s z) := by
  obtain ⟨i,hi,j,hj,h⟩ := JointAvoid.simultaneous T
    (fun z ↦ d * (x + r z) - b * (y + s z)) (fun z ↦ a * (y + s z) - c * (x + r z))
    hq hs hm hsize
  refine ⟨i,hi,j,hj,fixed _ _ _ _ _ _,fixed _ _ _ _ _ _,?_⟩
  rintro z hz p hP hp hc ⟨hx,hy⟩
  obtain ⟨h₁,h₂⟩ := back hd x y (r z) (s z) Q i j
  apply h z hz p hP hp hc
  rw [← h₁, ← h₂]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _),
    dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)⟩

end Erdos677.JointLattice
