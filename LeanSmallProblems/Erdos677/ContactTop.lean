module

public import LeanSmallProblems.Erdos677.Kernel
public import LeanSmallProblems.Erdos677.PeakPower

/-!
# 从辅助多项式读出无穷远处的一元首项

取 u = 1/m 与 v = n/m。把实际总次数放到分母，在 u = 0 时留下的
多项式非零，次数不超过原多项式对第二个变量的次数。
-/

@[expose] public section
namespace Erdos677.ContactTop
open Polynomial Finset Eliminate
noncomputable section

variable {G : Bi} {D m n : ℕ}

def chart (G : Bi) (D : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ j ∈ G.support, ∑ i ∈ (G.coeff j).support,
    (((G.coeff j).coeff i : ℤ) : ℝ) * z.1 ^ (D - (i+j)) * z.2 ^ j

lemma continuous_chart (G : Bi) (D : ℕ) : Continuous (chart G D) := by
  unfold chart
  fun_prop

lemma evaluate (hd : degreeBound G D) (hm : 0 < m) (n : ℕ) :
    (m : ℝ) ^ D * chart G D (1 / m, (n : ℝ) / m) = (atPair m n G : ℝ) := by
  change _ = ((eval₂ (evalRingHom (m : ℤ)) (n : ℤ) G : ℤ) : ℝ)
  rw [chart,mul_sum,eval₂_eq_sum,sum_def,Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  change _ = ((eval (m : ℤ) (G.coeff j) * (n : ℤ) ^ j : ℤ) : ℝ)
  rw [eval_eq_sum,sum_def,sum_mul,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : D - (i+j) + j + i = D := by have := hd j hj i hi; omega
  have hp : (m : ℝ) ^ D = (m : ℝ) ^ (D - (i+j)) * m ^ j * m ^ i := by
    rw [← pow_add,← pow_add,h]
  dsimp
  push_cast
  rw [hp,div_pow,div_pow,one_pow]
  field_simp

def face (G : Bi) (D : ℕ) : ℚ[X] :=
  ∑ j ∈ G.support, monomial j
    (∑ i ∈ (G.coeff j).support, (((G.coeff j).coeff i : ℤ) : ℚ) * 0 ^ (D - (i+j)))

lemma face_eval (G : Bi) (D : ℕ) (t : ℝ) : aeval t (face G D) = chart G D (0,t) := by
  simp only [face,map_sum,aeval_monomial,map_mul,map_intCast,map_pow,map_zero,chart]

lemma face_degree (G : Bi) (D : ℕ) : (face G D).natDegree ≤ G.natDegree := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp j hj)

theorem leading (hg : G ≠ 0) : ∃ D, degreeBound G D ∧ face G D ≠ 0 := by
  obtain ⟨j,hj,hmax⟩ := G.support.exists_max_image
    (fun j => (G.coeff j).natDegree + j) (support_nonempty.mpr hg)
  let d := (G.coeff j).natDegree
  have h : degreeBound G (d+j) :=
    fun b hb a ha => (Nat.add_le_add_right (le_natDegree_of_mem_supp _ ha) b).trans (hmax b hb)
  refine ⟨d+j,h,fun hz => ?_⟩
  have hi : d ∈ (G.coeff j).support := natDegree_mem_support_of_ne_zero (mem_support_iff.mp hj)
  have he := congrArg (fun p : ℚ[X] => p.coeff j) hz
  dsimp only [face] at he
  rw [finsetSum_coeff,coeff_zero,sum_eq_single_of_mem j hj (by
    intro b _ hb
    simp [hb]),coeff_monomial,Finsupp.single_eq_same] at he
  rw [sum_eq_single_of_mem d hi (by
    intro i hmem hne
    have ht : i ≤ d := le_natDegree_of_mem_supp _ hmem
    rw [zero_pow (by omega : d+j-(i+j) ≠ 0),mul_zero]),
    Nat.sub_self,pow_zero,mul_one] at he
  exact mem_support_iff.mp hi (by exact_mod_cast he)

end
end Erdos677.ContactTop
