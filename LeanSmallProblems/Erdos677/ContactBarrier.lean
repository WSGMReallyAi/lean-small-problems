module

public import LeanSmallProblems.Erdos677.ContactDense

/-!
# 全部位置同阶消去的刚性

在互异常数项的任意多条多项式弧上同时消失到 h 阶，且第二变量次数
小于弧的数目，则每个系数都含 X^h。适用于曲线各分支的截断。
-/

@[expose] public section
namespace Erdos677.ContactBarrier
open Polynomial Finset
noncomputable section

variable {K : Type*} [CommRing K] [IsDomain K]
variable {G : Polynomial K[X]} {S : Finset K} {t : K → K[X]} {h : ℕ}

theorem lift (ht : ∀ a ∈ S, (t a).eval 0 = a) (hd : G.natDegree < #S)
    (he : ∀ a ∈ S, X ^ h ∣ G.eval (t a)) :
    C (X ^ h : K[X]) ∣ G := by
  induction h generalizing G with
  | zero => simp
  | succ h ih =>
    have hz : G.map (evalRingHom 0) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S _
        ((natDegree_map_le ..).trans_lt hd)
      intro a ha
      have hn : (evalRingHom (0:K)) (t a) = a := ht a ha
      rw [← hn,eval_map_apply]
      obtain ⟨P,hP⟩ := he a ha
      rw [hP]
      simp
    have hh : C (X : K[X]) ∣ G := by
      apply (C_dvd_iff_dvd_coeff ..).mpr
      intro j
      have heq := congrArg (fun p : K[X] => p.coeff j) hz
      rw [coeff_map,coeff_zero] at heq
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      exact heq
    obtain ⟨H,rfl⟩ := hh
    rw [natDegree_C_mul X_ne_zero] at hd
    rw [pow_succ',map_mul]
    apply mul_dvd_mul_left
    refine ih hd ?_
    intro a ha
    have heq := he a ha
    rw [pow_succ',eval_mul,eval_C] at heq
    exact (mul_dvd_mul_iff_left X_ne_zero).mp heq

theorem rigidity (ht : ∀ a ∈ S, (t a).eval 0 = a) (hd : G.natDegree < #S)
    (he : ∀ a ∈ S, X ^ h ∣ G.eval (t a))
    (hl : ∀ j ∈ G.support, (G.coeff j).natDegree < h) : G = 0 := by
  have hn := (C_dvd_iff_dvd_coeff ..).mp (lift ht hd he)
  by_contra hz
  obtain ⟨j,hj⟩ := support_nonempty.mpr hz
  have hu := natDegree_le_of_dvd (hn j) (mem_support_iff.mp hj)
  rw [natDegree_X_pow] at hu
  exact (hl j hj).not_ge hu

end
end Erdos677.ContactBarrier
