module

public import LeanSmallProblems.TopKVoting.SparseOrderCost
public import LeanSmallProblems.TopKVoting.SparseMaskSigned

/-! # All reserve tests together miss a predecessor obstruction -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseIncompatible
open SparseMaskSigned SparseGreedy SparseOrderCost

def u : Fin 5 → A := fun i => .inr (![2,3,5,6,7] i)

lemma inj : Function.Injective u := by
  change ∀ i j : Fin 5, u i = u j → i = j
  decide

lemma price :
    (∑ i, ∑ j, both S x u (fun _ => 1) i j) = 2189/10 := by
  classical
  have hr (i : Fin 5) :
      (∑ j, both S x u (fun _ => 1) i j) =
        ![46,46,40,40,48] i * (199/200:ℝ) := by
    fin_cases i <;> norm_num [Fin.sum_univ_succ,both,S,x,u,q,tile,
      disjoint_insert_left,disjoint_singleton_left]
  simp_rw [hr]
  norm_num [Fin.sum_univ_succ]

lemma capacity :
    (∑ i, ((∑ v ∈ S (u i), w v) - 131)) = 106 := by
  norm_num [Fin.sum_univ_succ,sum_insert,S,u,tile,w]

theorem impossible {P : A → Finset A} {k : V → A → ℕ}
    (hk : History S P k) (hf : Fits S P w 131 x) : False := by
  have he := SparseOrderCost.lower hk (fun a => (xpos a).le) hf u inj (fun i => xpos _) (fun _ => 1)
    (fun _ => one_pos.le)
  simp only [one_mul,price,capacity] at he
  norm_num at he

theorem strict :
    (∀ F, SparsePackingTest.Pass S w 131 x F) ∧
    (∀ i, ∃ a, i ∈ S a ∧ SparsePairUnion.Heavy S w x 131 a) ∧
    ¬∃ P k, History S P k ∧ Fits S P w 131 x := by
  refine ⟨pass,fun i => ?_,?_⟩
  · obtain ⟨j,hj⟩ := covers i
    exact ⟨.inl j,hj,high j⟩
  rintro ⟨_,_,hk,hf⟩
  exact impossible hk hf

end TopKVoting.SparseIncompatible
