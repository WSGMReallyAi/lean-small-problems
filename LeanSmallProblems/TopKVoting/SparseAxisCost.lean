module

public import LeanSmallProblems.TopKVoting.SparseAxes

/-! # Cost and local certificate ceiling for the coordinate example -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseAxisCost
open SparseBlock SparseTerminal SparseLines SparseCeiling SparseSharing SparseAxes

variable (D : Data)

lemma t_le (j k : J) : t j ≤ t k ↔ j.val ≤ k.val := by
  unfold t
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3),add_le_add_iff_right]
  exact Nat.cast_le

theorem layers (j : J) : Partition (pack D) (t j) (fun i => line i j) := by
  classical
  let : DecidableEq A := fun _ _ => Classical.propDecidable _
  constructor
  · intro i
    refine ⟨(reports D i (line i j)).mpr rfl,fun a ha => ?_⟩
    have hm : 0 < key i a := (mem_names _ _ _).mp ha
    rw [size D a,t_le,rank_le]
    change _ ↔ key i (line i j) ≤ key i a
    rw [mine,by_stage i _ hm]
    omega
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  have he : (univ : Finset (pack D).V).filter (fun k => line k j = line i j) =
      names (pack D) (line i j) := by
    ext k
    rw [mem_filter,reports,level_line]
    simp
  rw [he]
  exact (size D (line i j)).symm

theorem cost : 3 * (pack D).T = (pack D).W := by
  let : DecidableEq A := fun _ _ => Classical.propDecidable _
  have he : (pack D).T = ((univ.image (fun i : V => line i 6)).card : ℝ) := by
    have hm (a : A) : a ∈ univ.image (fun i : V => line i 6) ↔ level a = 6 := by
      rw [mem_image]
      constructor
      · rintro ⟨i,_,rfl⟩; rfl
      intro h
      refine ⟨a.val.2,mem_univ _,?_⟩
      rw [← h]
      exact (incidence _ _).mpr fun _ _ => rfl
    change ∑ a : A, price a = _
    simp only [price,← hm,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,mul_one]
  rw [he,mul_comm]
  have h : t 6 = 3 := by norm_num [t]
  have heq := number (layers D 6)
  rw [h] at heq
  exact heq

theorem positive : 0 < (pack D).W := by
  change 0 < ∑ _ : V, (1:ℝ)/3
  exact sum_pos (fun _ _ => by norm_num) univ_nonempty

def height (j : Fin 6) := t j.castSucc

lemma layers_sum (a : A) : mass (pack D) a =
    1 + ∑ j : Fin 6, if height j < mass (pack D) a then (1:ℝ)/3 else 0 := by
  rw [size]
  generalize level a = k
  fin_cases k <;> norm_num [Fin.sum_univ_succ,height,t]

lemma harmonic : (1:ℝ) + ∑ j : Fin 6, (1/3) / height j = 621/280 := by
  norm_num [Fin.sum_univ_succ,height,t]

variable {D} {Z : Type} [Fintype Z]
  {v : Z → (pack D).V → ℝ} {z : Z → (pack D).A → (pack D).V → ℝ}
  {f : Z → (pack D).A}

/-- Even the best choice of the split, conditional allowances and
supported prefix prices for these reports is below the target. -/
theorem obstruction (G : ∀ j, Local (pack D) (v j))
    (hs : ∀ i, ∑ j, v j i = (pack D).w i)
    (ha : ∀ j i, 0 < v j i → 0 < (pack D).key i (f j))
    (hz : ∀ j a i, 0 ≤ z j a i) (hc : ∀ a, ∑ j, ∑ i, z j a i ≤ 1)
    (hg : ∀ j a, SparseAllowance.Covers (names (pack D)) (rank (pack D))
      (v j) a (G j).q (z j a)) :
    (∑ j, award (pack D) (f j) (v j) (G j).q) ≤ (pack D).W * (621/280) ∧
    (pack D).W * (621/280) < 7/2 * (pack D).W - 15/4 * (pack D).T := by
  refine ⟨?_,by linarith only [cost D,positive D]⟩
  rw [← harmonic]
  exact ceiling G (linear D) hs ha hz hc hg (layers_sum D)
    (fun _ => by unfold height t; positivity) (fun _ => by norm_num)
    (fun l => ⟨_, layers D l.castSucc⟩)

end TopKVoting.SparseAxisCost
