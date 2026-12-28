module

public import LeanSmallProblems.Erdos677.EscapeClock
public import LeanSmallProblems.Erdos677.EscapeAdjoint

/-!
# 一次处理两起点间所有容许长度

向前求最小碰撞长度（或越界），向后求最大碰撞长度（没有时返回零）。
下面的全称命题都没有把终点假设成零。
-/

@[expose] public section
namespace Erdos677.EscapePair
open EscapeClock EscapeAdjoint Function
variable {m n d : ℕ}

theorem last (m n d : ℕ) :
    IsGreatest {i | i ≤ d ∧ lcmInterval m i = lcmInterval n i}
      ((back (advance m n))^[d] d) := by
  simp only [← fixed]
  exact greatest (mono m n) (extensive m n) (zero m n) d

theorem earliest (m n d : ℕ) :
    d < (advance m n)^[d] 1 ∨
      IsLeast {i | 0 < i ∧ i ≤ d ∧ lcmInterval m i = lcmInterval n i}
        ((advance m n)^[d] 1) := by
  simp only [← fixed]
  exact least_or_escape (mono m n) (extensive m n) d

theorem dual (m n d : ℕ) :
    d < (advance m n)^[d] 1 ↔ (back (advance m n))^[d] d = 0 :=
  escape (mono m n) (extensive m n) (zero m n) d

theorem criterion (m n d : ℕ) :
    d < (advance m n)^[d] 1 ↔
    ∀ i, 0 < i → i ≤ d → lcmInterval m i ≠ lcmInterval n i := by
  rw [dual,collapse (mono m n) (extensive m n) (zero m n)]
  simp only [ne_eq,fixed]

theorem statement :
    StatementFC ↔ ∀ m n, n < m → m - n < (advance m n)^[m - n] 1 := by
  constructor
  · intro h m n hmn
    exact (criterion m n _).mpr fun i hi hid => h m n i hi (by omega)
  · intro h m n k hk hmn
    exact (criterion m n _).mp (h m n (by omega)) k hk (by omega)

theorem statement_back :
    StatementFC ↔ ∀ m n, n < m → (back (advance m n))^[m - n] (m - n) = 0 := by
  simp only [statement,dual]

end Erdos677.EscapePair
