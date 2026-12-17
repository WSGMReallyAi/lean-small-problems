module
public import LeanSmallProblems.RingPatterns.Verify
import LeanSmallProblems.RingPatterns.Normalize
import Mathlib.Tactic.FinCases

/-! 有序图案计数。行、列词按原次序编号，符号词按支撑证书给出的
代表次序编号。该置换仅取决于行列词，因此每个支撑仍恰有 52 种符号词。 -/
@[expose] public section
namespace RingPatterns
open Cert

namespace Cert

set_option maxHeartbeats 4000000 in
-- 检查编号唯一，存在性由 normalize 给出。
theorem unique_word : ∀ i j : Fin 52, Same (words i) (words j) → i = j := by
  unfold Same
  intro i
  fin_cases i <;> decide +kernel

def supportList : List (Fin 52 × Fin 52) :=
  (List.finRange 52).flatMap fun i =>
    ((List.finRange 52).filter fun j => decide (∀ a b,
      words i a = words i b → words j a = words j b → a = b)).map fun j => (i,j)

def block (d : Fin 20) (t : Fin 6) : ℕ :=
  ((List.finRange 52).filter fun z => (wit d z >>> 80) == t.val).length

def count (t : Fin 6) : ℕ :=
  (supportList.map fun ij => block (rep (red ij.1 ij.2)) t).sum

set_option maxHeartbeats 8000000 in
-- 穷举有序支撑，按代表上的符号词计数。
theorem census : supportList.length = 1153 ∧
    ∀ i : Fin 6, count i = ![59206,240,240,240,10,20] i := by
  constructor
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

end Cert
end RingPatterns
