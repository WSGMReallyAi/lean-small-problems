module

public import LeanSmallProblems.Erdos677.CutResidue

/-!
# 用不同素数阶的单位根限制首个非零幂和

每个素数可以自选精度。所有输入均为有限整数不等式。
-/

@[expose] public section
namespace Erdos677.CutRoots
open Finset Polynomial CutSeries
variable {k N W p : ℕ} {u : ℕ → ℤ} {S : Finset ℕ}

def enough (S : Finset ℕ) (k N W : ℕ) : Prop :=
  k < ∑ p ∈ S, (p - 1) ∧
  ∀ p ∈ S, p.Prime ∧ ∃ h : ℕ, h ≤ p - 1 ∧ h * (p - 1) ≤ N ∧ W < p ^ h

noncomputable def poly (k : ℕ) (u : ℕ → ℤ) : Polynomial ℂ :=
  ∑ i ∈ Ioc 0 k, C (u i : ℂ) * X ^ i

theorem degree_bound (k : ℕ) (u : ℕ → ℤ) : (poly k u).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi ↦
    (natDegree_C_mul_X_pow_le _ _).trans (mem_Ioc.mp hi).2

theorem root (hp : 0 < p) {z : ℂ} (hz : z ^ p = 1)
    (hf : ∀ j < p, ∑ i ∈ Ioc 0 k with i % p = j, u i = 0) :
    (poly k u).eval z = 0 := by
  rw [poly, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hd (i : ℕ) : z ^ i = z ^ (i % p) := by
    calc
      z ^ i = z ^ (i % p + p * (i / p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [← sum_fiberwise_of_maps_to (t := range p) (g := fun i ↦ i % p)
    (fun i _ ↦ mem_range.mpr (Nat.mod_lt _ hp))]
  apply Finset.sum_eq_zero
  intro j hj
  have h : ∑ i ∈ Ioc 0 k with i % p = j, (u i : ℂ) = 0 := by
    exact_mod_cast hf j (mem_range.mp hj)
  calc
    _ = ∑ i ∈ Ioc 0 k with i % p = j, (u i : ℂ) * z ^ j := by
      exact sum_congr rfl fun i hi ↦ by rw [hd i, (mem_filter.mp hi).2]
    _ = 0 := by rw [← Finset.sum_mul, h, zero_mul]

theorem many (hs : enough S k N W) :
    k < (S.biUnion (fun p ↦ primitiveRoots p ℂ)).card := by
  classical
  have hd : (S : Set ℕ).PairwiseDisjoint (fun p ↦ primitiveRoots p ℂ) := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact hne (((mem_primitiveRoots (hs.2 p hp).1.pos).mp hz).unique
      ((mem_primitiveRoots (hs.2 q hq).1.pos).mp hz'))
  rw [card_biUnion hd]
  refine hs.1.trans_eq (sum_congr rfl ?_)
  intro p hp
  rw [(Complex.isPrimitiveRoot_exp p (hs.2 p hp).1.ne_zero).card_primitiveRoots,
    Nat.totient_prime (hs.2 p hp).1]

/-- 对整数权重，有限个幂和已经可以检测它是否恒为零。 -/
theorem detect (hs : enough S k N W) (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs ≤ W)
    (hz : ∀ r ≤ N, moment k u r = 0) : ∀ i ∈ Ioc 0 k, u i = 0 := by
  classical
  let T := S.biUnion (fun p ↦ primitiveRoots p ℂ)
  have hP : poly k u = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z : T ↦ (z : ℂ))
      Subtype.val_injective
    · intro z
      obtain ⟨p,hp,hr⟩ := Finset.mem_biUnion.mp z.property
      obtain ⟨hpr,h,hh,hn,hb⟩ := hs.2 p hp
      exact root hpr.pos ((mem_primitiveRoots hpr.pos).mp hr).pow_eq_one
        fun _ hj ↦ CutResidue.fiber hz hpr hh hn (hw.trans_lt hb) hj
    · rw [Fintype.card_coe]
      exact (degree_bound k u).trans_lt (many hs)
  intro i hi
  have he := congrArg (fun P : Polynomial ℂ ↦ P.coeff i) hP
  simpa [poly, finsetSum_coeff, coeff_C_mul_X_pow, hi] using he

end Erdos677.CutRoots
