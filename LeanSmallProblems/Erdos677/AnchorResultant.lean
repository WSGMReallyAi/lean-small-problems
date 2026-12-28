module

public import LeanSmallProblems.Erdos677.AnchorDivision

/-!
# 任意交换环上的二元结式次数界

Sylvester 矩阵每列的次数预算减去行号，再对置换求和。
-/

@[expose] public section
namespace Erdos677.AnchorResultant
open Polynomial Finset AnchorDivision
open scoped Polynomial.Bivariate
variable {R : Type*} [CommRing R] {F G : R[X][Y]} {a b : ℕ}

theorem entry (hf : bound a F) (hg : bound b G) (i j : Fin (a + b))
    (hne : sylvester F G a b i j ≠ 0) :
    (sylvester F G a b i j).natDegree + i.val ≤ j.val + if j.val < a then b else 0 := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd,
      Set.mem_Icc] at hne ⊢
    split at hne
    · rename_i hj
      rw [ite_eq_left hj, ite_eq_left j.isLt]
      have := hg _ hne
      omega
    · contradiction
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd,
      Set.mem_Icc] at hne ⊢
    split at hne
    · rename_i hj
      rw [ite_eq_left hj, ite_eq_right (by omega : ¬a + j.val < a)]
      have := hf _ hne
      omega
    · contradiction

theorem budget (a b : ℕ) :
    (∑ j : Fin (a + b), if j.val < a then b else 0) = a * b := by
  rw [Fin.sum_univ_add]
  simp

theorem term (hf : bound a F) (hg : bound b G) (σ : Equiv.Perm (Fin (a + b))) :
    (∏ j, sylvester F G a b (σ j) j).natDegree ≤ a * b := by
  by_cases he : ∏ j, sylvester F G a b (σ j) j = 0
  · simp [he]
  apply (natDegree_prod_le _ _).trans
  have hh := Finset.sum_le_sum (s := univ)
    (fun j hj ↦ entry hf hg (σ j) j (fun hz ↦ he (prod_eq_zero hj hz)))
  rw [sum_add_distrib,sum_add_distrib,budget, Equiv.sum_comp σ Fin.val] at hh
  omega

theorem degree (hf : bound a F) (hg : bound b G) :
    (resultant F G a b).natDegree ≤ a * b := by
  rw [resultant, Matrix.det_apply]
  exact natDegree_sum_le_of_forall_le _ _ (fun σ _ ↦
    (natDegree_smul_le _ _).trans (term hf hg σ))

theorem combine (hf : bound a F) (hg : bound b G) (hd : a ≠ 0 ∨ b ≠ 0) (z y : R) :
    ∃ A B : R, F.evalEval z y * A + G.evalEval z y * B = (resultant F G a b).eval z := by
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant F G hf.outer hg.outer hd
  exact ⟨A.evalEval z y, B.evalEval z y, by
    rw [← evalEval_mul,← evalEval_mul,← evalEval_add,he,evalEval_C]⟩

end Erdos677.AnchorResultant
