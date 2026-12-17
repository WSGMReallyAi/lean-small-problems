module
public import LeanSmallProblems.RingPatterns.Data
import Mathlib.Tactic.FinCases

/-! 每个五字母词的相等关系由十个比较决定。按首次出现的顺序，
依次判断新标签等于哪个旧标签或为新值，恰有 52 个叶子。 -/
@[expose] public section
namespace RingPatterns.Cert

private theorem same_five (f g : Word) (h :
    (f 0 = f 1 ↔ g 0 = g 1) ∧
    (f 0 = f 2 ↔ g 0 = g 2) ∧
    (f 0 = f 3 ↔ g 0 = g 3) ∧
    (f 0 = f 4 ↔ g 0 = g 4) ∧
    (f 1 = f 2 ↔ g 1 = g 2) ∧
    (f 1 = f 3 ↔ g 1 = g 3) ∧
    (f 1 = f 4 ↔ g 1 = g 4) ∧
    (f 2 = f 3 ↔ g 2 = g 3) ∧
    (f 2 = f 4 ↔ g 2 = g 4) ∧
    (f 3 = f 4 ↔ g 3 = g 4)) : Same f g := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue] <;> grind

set_option maxHeartbeats 4000000 in
-- 首次出现编号的完整决策树。
theorem normalize (f : Word) : ∃ i : Fin 52, Same f (words i) := by
  by_cases h10 : f 0 = f 1
  · by_cases h20 : f 0 = f 2
    · by_cases h30 : f 0 = f 3
      · by_cases h40 : f 0 = f 4
        · use 0
          have e : words 0 = ![0,0,0,0,0] := funext (by decide +kernel)
          rw [e]
          apply same_five
          simp; grind
        use 1
        have e : words 1 = ![0,0,0,0,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h40 : f 0 = f 4
      · use 2
        have e : words 2 = ![0,0,0,1,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 3 = f 4
      · use 3
        have e : words 3 = ![0,0,0,1,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 4
      have e : words 4 = ![0,0,0,1,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h30 : f 0 = f 3
    · by_cases h40 : f 0 = f 4
      · use 5
        have e : words 5 = ![0,0,1,0,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 2 = f 4
      · use 6
        have e : words 6 = ![0,0,1,0,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 7
      have e : words 7 = ![0,0,1,0,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h31 : f 2 = f 3
    · by_cases h40 : f 0 = f 4
      · use 8
        have e : words 8 = ![0,0,1,1,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 2 = f 4
      · use 9
        have e : words 9 = ![0,0,1,1,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 10
      have e : words 10 = ![0,0,1,1,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h40 : f 0 = f 4
    · use 11
      have e : words 11 = ![0,0,1,2,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 2 = f 4
    · use 12
      have e : words 12 = ![0,0,1,2,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 3 = f 4
    · use 13
      have e : words 13 = ![0,0,1,2,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 14
    have e : words 14 = ![0,0,1,2,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h20 : f 0 = f 2
  · by_cases h30 : f 0 = f 3
    · by_cases h40 : f 0 = f 4
      · use 15
        have e : words 15 = ![0,1,0,0,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 1 = f 4
      · use 16
        have e : words 16 = ![0,1,0,0,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 17
      have e : words 17 = ![0,1,0,0,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h31 : f 1 = f 3
    · by_cases h40 : f 0 = f 4
      · use 18
        have e : words 18 = ![0,1,0,1,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 1 = f 4
      · use 19
        have e : words 19 = ![0,1,0,1,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 20
      have e : words 20 = ![0,1,0,1,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h40 : f 0 = f 4
    · use 21
      have e : words 21 = ![0,1,0,2,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 1 = f 4
    · use 22
      have e : words 22 = ![0,1,0,2,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 3 = f 4
    · use 23
      have e : words 23 = ![0,1,0,2,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 24
    have e : words 24 = ![0,1,0,2,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h21 : f 1 = f 2
  · by_cases h30 : f 0 = f 3
    · by_cases h40 : f 0 = f 4
      · use 25
        have e : words 25 = ![0,1,1,0,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 1 = f 4
      · use 26
        have e : words 26 = ![0,1,1,0,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 27
      have e : words 27 = ![0,1,1,0,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h31 : f 1 = f 3
    · by_cases h40 : f 0 = f 4
      · use 28
        have e : words 28 = ![0,1,1,1,0] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      by_cases h41 : f 1 = f 4
      · use 29
        have e : words 29 = ![0,1,1,1,1] := funext (by decide +kernel)
        rw [e]
        apply same_five
        simp; grind
      use 30
      have e : words 30 = ![0,1,1,1,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h40 : f 0 = f 4
    · use 31
      have e : words 31 = ![0,1,1,2,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 1 = f 4
    · use 32
      have e : words 32 = ![0,1,1,2,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 3 = f 4
    · use 33
      have e : words 33 = ![0,1,1,2,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 34
    have e : words 34 = ![0,1,1,2,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h30 : f 0 = f 3
  · by_cases h40 : f 0 = f 4
    · use 35
      have e : words 35 = ![0,1,2,0,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 1 = f 4
    · use 36
      have e : words 36 = ![0,1,2,0,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 2 = f 4
    · use 37
      have e : words 37 = ![0,1,2,0,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 38
    have e : words 38 = ![0,1,2,0,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h31 : f 1 = f 3
  · by_cases h40 : f 0 = f 4
    · use 39
      have e : words 39 = ![0,1,2,1,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 1 = f 4
    · use 40
      have e : words 40 = ![0,1,2,1,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 2 = f 4
    · use 41
      have e : words 41 = ![0,1,2,1,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 42
    have e : words 42 = ![0,1,2,1,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h32 : f 2 = f 3
  · by_cases h40 : f 0 = f 4
    · use 43
      have e : words 43 = ![0,1,2,2,0] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h41 : f 1 = f 4
    · use 44
      have e : words 44 = ![0,1,2,2,1] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    by_cases h42 : f 2 = f 4
    · use 45
      have e : words 45 = ![0,1,2,2,2] := funext (by decide +kernel)
      rw [e]
      apply same_five
      simp; grind
    use 46
    have e : words 46 = ![0,1,2,2,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h40 : f 0 = f 4
  · use 47
    have e : words 47 = ![0,1,2,3,0] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h41 : f 1 = f 4
  · use 48
    have e : words 48 = ![0,1,2,3,1] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h42 : f 2 = f 4
  · use 49
    have e : words 49 = ![0,1,2,3,2] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  by_cases h43 : f 3 = f 4
  · use 50
    have e : words 50 = ![0,1,2,3,3] := funext (by decide +kernel)
    rw [e]
    apply same_five
    simp; grind
  use 51
  have e : words 51 = ![0,1,2,3,4] := funext (by decide +kernel)
  rw [e]
  apply same_five
  simp; grind
end RingPatterns.Cert
