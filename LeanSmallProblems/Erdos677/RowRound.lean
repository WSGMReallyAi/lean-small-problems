module

public import LeanSmallProblems.Erdos677.CenterProbe
public import LeanSmallProblems.Erdos677.Period

/-!
# 乘数给出的离散间隔与单侧近似
-/

@[expose] public section
namespace Erdos677.RowRound
open Finset RatioGap Period

variable {a b T r s x y k : ℕ}

/-- a / b 是 s / r 的单侧近似。只要求 r 整除 T s。 -/
theorem criterion (hr : 0 < r) (hT : 0 < T)
    (hl : a * r ≤ b * s) (hu : T * (b * s) < (T + 1) * (a * r)) :
    r = s ↔ r ∣ T * s ∧ a ≤ b ∧ T * b < (T + 1) * a := by
  constructor
  · rintro rfl
    refine ⟨dvd_mul_left _ _,Nat.le_of_mul_le_mul_right hl hr,?_⟩
    rw [← mul_assoc,← mul_assoc] at hu
    exact Nat.lt_of_mul_lt_mul_right hu
  rintro ⟨⟨n,hn⟩,hab,hba⟩
  have hn₁ : n ≤ T := by
    have hh : b * r * n < b * r * (T + 1) := calc
      _ = b * (r * n) := by ring
      _ = T * (b * s) := by rw [← hn]; ring
      _ < (T + 1) * (a * r) := hu
      _ ≤ (T + 1) * (b * r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab)
      _ = _ := by ring
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)
  have hn₂ : T ≤ n := by
    have hh : b * r * (T * T) < b * r * ((T + 1) * n) := calc
      _ = (T * b) * (T * r) := by ring
      _ < ((T + 1) * a) * (T * r) := Nat.mul_lt_mul_of_pos_right hba (by positivity)
      _ = T * (T + 1) * (a * r) := by ring
      _ ≤ T * (T + 1) * (b * s) := Nat.mul_le_mul_left _ hl
      _ = b * (T + 1) * (T * s) := by ring
      _ = _ := by rw [hn]; ring
    have h := Nat.lt_of_mul_lt_mul_left hh
    by_contra! ht
    nlinarith [Nat.mul_le_mul_left T (show n + 1 ≤ T from ht)]
  rw [le_antisymm hn₁ hn₂,mul_comm r] at hn
  exact (Nat.eq_of_mul_eq_mul_left hT hn).symm

/-- 对每一行可指定一部分未查因子，只需其公倍数。 -/
theorem coverage (h : ∀ i ∈ Ioc x (x + k), ∃ d b : ℕ,
    i = b * d ∧ b ∣ T ∧ d ∣ lcmInterval y k) :
    lcmInterval x k ∣ T * lcmInterval y k := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨d,b,he,hb,hd⟩ := h i hi
  exact he ▸ (show b * d ∣ T * lcmInterval y k from mul_dvd_mul hb hd)

theorem omitRows {J : Finset ℕ} (hT : ∀ i ∈ J, i ∣ T)
    (h : ∀ i ∈ Ioc x (x + k), i ∉ J → i ∣ lcmInterval y k) :
    lcmInterval x k ∣ T * lcmInterval y k := by
  apply coverage
  intro i hi
  by_cases hn : i ∈ J
  · exact ⟨1,i,(mul_one _).symm,hT i hn,one_dvd _⟩
  exact ⟨i,1,(one_mul _).symm,one_dvd _,h i hi hn⟩

end Erdos677.RowRound
