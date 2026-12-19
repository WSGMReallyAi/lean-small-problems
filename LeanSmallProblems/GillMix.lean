module

public import LeanSmallProblems.GillBound

/-! Mixing machines by a single random choice of the initial component. -/
@[expose] public section
noncomputable section
namespace Gill.PFA
open Finset
variable {A : Type} {k l : ℕ} {w : ℝ}
variable (M : PFA A k) (N : PFA A l) (hw : 0 ≤ w) (hu : w ≤ 1)

theorem score_le (v : List A) : M.score v ≤ 1 := by
  rw [score, run_eq]
  exact (sum_le_sum fun i _ => mul_le_of_le_one_right (M.nonneg i)
    (M.back_unit v i).2).trans_eq M.total

def block (a : A) : Fin k ⊕ Fin l → Fin k ⊕ Fin l → ℝ
  | .inl i, .inl j => M.P a i j
  | .inr i, .inr j => N.P a i j
  | _, _ => 0

local notation "e" => (finSumFinEquiv (m := k) (n := l))

def mix (hw : 0 ≤ w) (hu : w ≤ 1) : PFA A (k + l) where
  start i := Sum.elim (fun j => w * M.start j) (fun j => (1 - w) * N.start j) ((e).symm i)
  nonneg i := by
    cases (e).symm i with
    | inl j => exact mul_nonneg hw (M.nonneg j)
    | inr j => exact mul_nonneg (sub_nonneg.mpr hu) (N.nonneg j)
  total := by
    rw [← (e).sum_comp, Fintype.sum_sum_type]
    simp [← mul_sum, M.total, N.total]
  P a i j := block M N a ((e).symm i) ((e).symm j)
  pos a i j := by
    cases (e).symm i <;> cases (e).symm j <;> simp [block, M.pos, N.pos]
  row a i := by
    rw [← (e).sum_comp, Fintype.sum_sum_type]
    cases (e).symm i <;> simp [block, M.row, N.row]
  accept i := Sum.elim M.accept N.accept ((e).symm i)
  binary i := by
    cases (e).symm i with
    | inl j => exact M.binary j
    | inr j => exact N.binary j

theorem mix_score (v : List A) :
    (mix M N hw hu).score v = w * M.score v + (1 - w) * N.score v := by
  have back_eq (u : List A) (i : Fin k ⊕ Fin l) :
      (mix M N hw hu).back u (e i) = Sum.elim (M.back u) (N.back u) i := by
    induction u generalizing i with
    | nil => simp [back, mix]
    | cons a u ih =>
      simp only [back]
      rw [← (e).sum_comp, Fintype.sum_sum_type]
      simp only [ih]
      cases i <;> simp [mix, block]
  rw [score, run_eq, ← (e).sum_comp, Fintype.sum_sum_type]
  simp only [back_eq]
  simp [mix, score, run_eq, mul_sum, mul_assoc]

end Gill.PFA
