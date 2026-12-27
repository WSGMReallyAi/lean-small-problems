module

public import LeanSmallProblems.TopKVoting.SparseLocal
public import LeanSmallProblems.TopKVoting.SparseRedistribute

/-! # Redistributing the six-name witness and a sufficient general test -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSpread
open SparseBlock SparseCone SparseRedistribute

variable {B : Block} {z : Sheet B} {d : ℝ}

lemma proportional (hz : Feasible B z) (hd : 0 ≤ d) (h : B.V → ℝ)
    (hh : ∀ i, 0 ≤ h i) (ht : ∀ i a, 0 < B.key i a → t B z a ≤ h i) :
    Pack B d (∑ i, z.1 i / h i * d) (fun i => z.1 i / h i * d) := by
  have hw i : 0 ≤ z.1 i := hz.nn.1 i
  refine ⟨fun i => mul_nonneg (div_nonneg (hw i) (hh i)) hd,rfl,fun a => ?_⟩
  have hb : ∀ i, (if 0 < B.key i a then z.1 i / h i * d else 0) ≤
      (z.1 i * if 0 < B.key i a then (1:ℝ) else 0) / t B z a * d := by
    intro i
    by_cases ha : 0 < B.key i a
    · simp only [ite_eq_left ha,mul_one]
      apply mul_le_mul_of_nonneg_right _ hd
      rcases (hw i).eq_or_lt with he|he
      · simp [← he]
      have hp : 0 < t B z a := he.trans_le (by
        simpa only [t,ite_eq_left ha,mul_one] using (single_le_sum (s := univ)
          (f := fun j => z.1 j * if 0 < B.key j a then (1:ℝ) else 0)
          (fun j _ => mul_nonneg (hw j) (by split <;> norm_num)) (mem_univ i)))
      exact div_le_div_of_nonneg_left (hw i) hp (ht i a ha)
    simp [ha]
  apply (sum_le_sum (s := univ) fun i _ => hb i).trans
  rw [← sum_mul,← sum_div]
  change t B z a / t B z a * d ≤ d
  by_cases he : t B z a = 0
  · simp [he,hd]
  rw [div_self he,one_mul]

theorem enough (hz : Feasible B z) (hd : 0 ≤ d) (h : B.V → ℝ)
    (hh : ∀ i, 0 ≤ h i) (ht : ∀ i a, 0 < B.key i a → t B z a ≤ h i)
    (he : E B z ≤ ∑ i, z.1 i / h i * d) :
    ∀ u, Covers B u → E B z ≤ d * ∑ a, u a :=
  fun _ hu => he.trans ((proportional hz hd h hh ht).upper hu)

open SparseLocal

/-- Keeping the relative voter weights is sufficient for this example. -/
def moved (i : V) := w i * (157/105)

theorem fixed : Pack block (15/4) (E block (original block)) moved := by
  rw [values.2.1]
  change (∀ i : V, 0 ≤ moved i) ∧ ∑ i, moved i = 157/31 ∧
    ∀ a : A, (∑ i, if 0 < key i a then moved i else 0) ≤ 15/4
  norm_num [A,V,moved,w,key,Fin.sum_univ_succ,Fin.forall_fin_succ]

/-- The chosen cover is optimal for the same incidence matrix. -/
theorem minimum : IsLeast {t : ℝ | ∃ u, Covers block u ∧ t = ∑ a, u a} (3/2) := by
  refine ⟨⟨block.u,⟨block.u0,block.cover⟩,values.2.2.symm⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hp : Pack block 1 (3/2) (fun i => w i * (31/70)) := by
    change (∀ i : V, 0 ≤ w i * (31/70)) ∧ ∑ i, w i * (31/70) = 3/2 ∧
      ∀ a : A, (∑ i, if 0 < key i a then w i * (31/70) else 0) ≤ 1
    norm_num [A,V,w,key,Fin.sum_univ_succ,Fin.forall_fin_succ]
  simpa only [one_mul] using hp.upper hv

theorem all_covers : ∀ v, Covers block v → E block (original block) ≤ 15/4 * ∑ a, v a :=
  fun _ hv => fixed.upper hv

end TopKVoting.SparseSpread
