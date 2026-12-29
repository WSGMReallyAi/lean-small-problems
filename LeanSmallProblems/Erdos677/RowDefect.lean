module

public import LeanSmallProblems.Erdos677.RowRestore

/-!
# 同一个中心检验对两侧未覆盖部分的共同限制
-/

@[expose] public section
namespace Erdos677.RowDefect
open Finset RatioGap Period RowRestore RowAccuracy

variable {r s g a b T k x y : ℕ}

lemma near (hb : 0 < b) (hs : 0 < s)
    (hl : a * r ≤ b * s) (hu : T * (b * s) < (T + 1) * (a * r))
    (hab : a ≤ b) (hba : T * b < (T + 1) * a) :
    T * r < (T + 1) * s ∧ T * s < (T + 1) * r := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := b)
    rcases Nat.eq_zero_or_pos r with hr|hr
    · rw [hr,mul_zero,mul_zero]; positivity
    calc
      _ = T * b * r := by ring
      _ < (T + 1) * a * r := Nat.mul_lt_mul_of_pos_right hba hr
      _ = (T + 1) * (a * r) := by ring
      _ ≤ (T + 1) * (b * s) := Nat.mul_le_mul_left _ hl
      _ = _ := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  calc
    _ = T * (b * s) := by ring
    _ < (T + 1) * (a * r) := hu
    _ ≤ (T + 1) * (b * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab)
    _ = _ := by ring

lemma smaller (hr : g ∣ r) (hs : g ∣ s) (h : r < s) (hu : T * s < (T + 1) * r) :
    T * g < r ∧ T * g < s := by
  have hi := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hs hr)
  have ht := Nat.mul_le_mul_left T (show r + g ≤ s by omega)
  constructor <;> nlinarith

theorem both (hk : 0 < k) (hxy : x ≤ y)
    (hh : (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2)
    (hw : test x y k T) (hne : lcmInterval x k ≠ lcmInterval y k)
    (hx : g ∣ lcmInterval x k) (hy : g ∣ lcmInterval y k) :
    T * g < lcmInterval x k ∧ T * g < lcmInterval y k := by
  have hl := center_power k hxy
  have hu := centers (y := y) hk hh
  rw [← recover x k,← recover y k,← mul_assoc,← mul_assoc] at hl
  rw [← recover x k,← recover y k,← mul_assoc (center x k ^ k),
    ← mul_assoc (center y k ^ k)] at hu
  have hp : 0 < center x k ^ k * loss y k :=
    Nat.mul_pos (pow_pos (by unfold center; omega) _) (loss_pos _ _)
  have he := near hp (lcmInterval_pos _ _) hl hu hw.1 hw.2
  rcases hne.lt_or_gt with h|h
  · exact smaller hx hy h he.2
  exact (smaller hy hx h he.1).symm

/-- 通过检验却不同值时，任意不超过 T 的正整数都不能独自补足任一侧的缺口。 -/
theorem escape (hk : 0 < k) (hxy : x ≤ y)
    (hh : (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2)
    (hw : test x y k T) (hne : lcmInterval x k ≠ lcmInterval y k)
    {u : ℕ} (hu : 0 < u) (hut : u ≤ T) :
    (¬ lcmInterval x k ∣ u * lcmInterval y k) ∧
    (¬ lcmInterval y k ∣ u * lcmInterval x k) := by
  have he := both hk hxy hh hw hne (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h₁ := Nat.mul_le_mul_right (Nat.gcd (lcmInterval x k) (lcmInterval y k)) hut
  constructor
  · intro hd
    have ht := Nat.dvd_gcd (dvd_mul_left _ u) hd
    rw [Nat.gcd_mul_left] at ht
    exact (he.1.not_ge (Nat.le_of_dvd (by have := lcmInterval_pos x k; positivity) ht |>.trans h₁))
  intro hd
  have ht := Nat.dvd_gcd hd (dvd_mul_left _ u)
  rw [Nat.gcd_mul_left] at ht
  exact (he.2.not_ge (Nat.le_of_dvd (by have := lcmInterval_pos x k; positivity) ht |>.trans h₁))

end Erdos677.RowDefect
