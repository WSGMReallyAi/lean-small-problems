module

public import LeanSmallProblems.Erdos677.RowRound
public import LeanSmallProblems.Erdos677.RowAccuracy

/-!
# 真实损耗和中心条件允许略去整行
-/

@[expose] public section
namespace Erdos677.RowRestore
open Finset RatioGap Period RowAccuracy RowRound

variable {x y k T i : ℕ}

def test (x y k T : ℕ) :=
  let a := center y k ^ k * loss x k
  let b := center x k ^ k * loss y k
  a ≤ b ∧ T * b < (T + 1) * a

theorem clock (hk : 0 < k) (hxy : x ≤ y) (ht : 0 < T)
    (hh : (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2) :
    lcmInterval x k = lcmInterval y k ↔
      lcmInterval x k ∣ T * lcmInterval y k ∧ test x y k T := by
  have hl := center_power k hxy
  have hu := centers (y := y) hk hh
  rw [← recover x k,← recover y k,← mul_assoc,← mul_assoc] at hl
  rw [← recover x k,← recover y k,← mul_assoc (center x k ^ k),
    ← mul_assoc (center y k ^ k)] at hu
  exact criterion (lcmInterval_pos x k) ht hl hu

/-- 任意删项，按同一公倍数 T 计入丢失的因子。 -/
theorem many (hk : 0 < k) (hxy : x ≤ y) (ht : 0 < T)
    (hh : (T + 1) * k * (k - 1) ^ 2 < center x k ^ 2)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, i ∣ T) :
    lcmInterval x k = lcmInterval y k ↔ test x y k T ∧
      ∀ i ∈ Ioc x (x + k), i ∉ J → i ∣ lcmInterval y k := by
  constructor
  · intro he
    refine ⟨((clock hk hxy ht hh).mp he).2,?_⟩
    intro i hi _
    rw [← he]
    exact dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2
  rintro ⟨h,h₁⟩
  exact (clock hk hxy ht hh).mpr ⟨omitRows hJ h₁,h⟩

/-- 可以事先指定略去早段任意一项。测试不使用被省去项在晚段的命中位置。 -/
theorem any_one (hk : 0 < k) (hxy : x ≤ y)
    (hh : k * (k - 1) ^ 2 ≤ 4 * x) (hi : i ∈ Ioc x (x + k)) :
    lcmInterval x k = lcmInterval y k ↔ test x y k i ∧
      ∀ j ∈ Ioc x (x + k), j ≠ i → j ∣ lcmInterval y k := by
  have hp := mem_Ioc.mp hi
  simpa only [mem_singleton] using
    many hk hxy (by omega : 0 < i) (threshold hp.2 hh) {i} (by simp)

end Erdos677.RowRestore
