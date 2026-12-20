module

public import LeanSmallProblems.Erdos677.Anchor

/-!
# 参数的高次整除及独立的次数界
-/

@[expose] public section
namespace Erdos677.Path
open Polynomial Finset

variable {k A B t g : ℕ} {p q : ℤ[X]}

/-- 最低非零项之后若有 g-1 个空位，可一次提取 g 次幂。 -/
theorem gap_dvd (ht : 0 < t) (he : p.eval (t : ℤ) = 0)
    (hg : ∀ j, p.natTrailingDegree < j → j < p.natTrailingDegree + g → p.coeff j = 0) :
    t ^ g ∣ p.trailingCoeff.natAbs := by
  let d := p.natTrailingDegree
  have h : (t : ℤ) ^ (d + g) ∣ p.coeff d * (t : ℤ) ^ d := by
    apply dvd_term_of_isRoot_of_dvd_terms d (IsRoot.def.mpr he)
    intro j hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [coeff_eq_zero_of_lt_natTrailingDegree h,zero_mul]
      exact dvd_zero _
    by_cases hh : j < d + g
    · rw [hg j h hh,zero_mul]
      exact dvd_zero _
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt hh)) _
  rw [pow_add,mul_comm (p.coeff d)] at h
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact (mul_dvd_mul_iff_left (by positivity : (t : ℤ) ^ d ≠ 0)).mp h

lemma block_bound (k : ℕ) (p : ℤ[X]) : (block k p).natDegree ≤ k * p.natDegree := by
  unfold block
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_add_C,sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul,le_refl]

/-- 对任意有限参数集直接按次数计数，不用最低非零系数的大小。 -/
theorem root_count {S : Finset ℤ} (hn : difference k A B p q ≠ 0)
    (hs : ∀ z ∈ S, (difference k A B p q).eval z = 0) :
    S.card ≤ k * max p.natDegree q.natDegree := by
  have h : S ⊆ (difference k A B p q).roots.toFinset :=
    fun z hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (IsRoot.def.mpr (hs z hz)))
  apply (card_le_card h).trans
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' _).trans
  unfold difference
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_C_le _ _).trans ((block_bound k p).trans
      (Nat.mul_le_mul_left _ (le_max_left _ _))))
    ((natDegree_mul_C_le _ _).trans ((block_bound k q).trans
      (Nat.mul_le_mul_left _ (le_max_right _ _)))))

/-- 起点由同一格的参数线性给出时，零必为额外一根。 -/
theorem linear_count {S : Finset ℤ} (hn : difference k A B p q ≠ 0)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) (hz : 0 ∉ S)
    {i j : ℕ} (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hx : p.eval 0 = -(i : ℤ)) (hy : q.eval 0 = -(j : ℤ))
    (hs : ∀ z ∈ S, (difference k A B p q).eval z = 0) :
    S.card + 1 ≤ k := by
  have zero_root {f : ℤ[X]} {u : ℕ} (hu : u ∈ Ioc 0 k) (hf : f.eval 0 = -(u : ℤ)) :
      (block k f).eval 0 = 0 := by
    rw [block,eval_prod]
    exact prod_eq_zero hu (by rw [eval_add,eval_C,hf,neg_add_cancel])
  rw [← card_insert_of_notMem hz]
  apply le_trans (root_count hn ?_) ((Nat.mul_le_mul_left k (max_le hp hq)).trans_eq (mul_one _))
  intro z hz'
  rcases mem_insert.mp hz' with rfl|h
  · rw [difference,eval_sub,eval_mul,eval_mul,zero_root hi hx,zero_root hj hy,
      zero_mul,zero_mul,sub_zero]
  exact hs z h

end Erdos677.Path
