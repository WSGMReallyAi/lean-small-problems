module

public import LeanSmallProblems.Erdos677.AnchorResultant
public import LeanSmallProblems.Erdos677.AnchorProjection

/-!
# 变方向的投影换元

把整数二元式 F 变为 F(Z-bY,Y)。b 是新的不定元。
-/

@[expose] public section
namespace Erdos677.AnchorShear
open Polynomial Finset AnchorDivision AnchorContent AnchorProjection
open scoped Polynomial.Bivariate

variable {R ι : Type*} [CommRing R] {a b j : ℕ} {F G : R[X][Y]}

theorem sum_limit {S : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ S, f i ≠ 0 → j + (f i).natDegree ≤ a) (hne : ∑ i ∈ S, f i ≠ 0) :
    j + (∑ i ∈ S, f i).natDegree ≤ a := by
  have hj : j ≤ a := by
    by_contra h
    apply hne
    apply sum_eq_zero
    intro i hi
    by_contra hn
    have := hf i hi hn
    omega
  have ht : (∑ i ∈ S, f i).natDegree ≤ a - j := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases he : f i = 0
    · simp [he]
    have := hf i hi he
    omega
  omega

theorem sum_bound {S : Finset ι} {f : ι → R[X][Y]} (h : ∀ i ∈ S, bound a (f i)) :
    bound a (∑ i ∈ S, f i) := by
  intro t
  rw [finsetSum_coeff]
  exact sum_limit (fun i hi ↦ h i hi t)

theorem mul_bound (hf : bound a F) (hg : bound b G) : bound (a + b) (F * G) := by
  intro t
  rw [coeff_mul]
  apply sum_limit
  intro z hz hn
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  have := hf _ (left_ne_zero_of_mul hn)
  have := hg _ (right_ne_zero_of_mul hn)
  have := natDegree_mul_le (p := F.coeff z.1) (q := G.coeff z.2)
  omega

theorem const_bound (s : R) : bound 0 (CC s) := by
  intro i
  by_cases hi : i = 0
  · simp [hi,CC]
  simp [CC,coeff_C,hi]

theorem pow_bound (h : bound 1 F) (i : ℕ) : bound i (F ^ i) := by
  induction i with
  | zero => simpa [CC] using const_bound (1 : R)
  | succ i ih =>
    rw [pow_succ]
    exact mul_bound ih h

theorem var_bound : bound 1 (X : R[X][Y]) := by
  intro t
  by_cases ht : t = 1 <;> simp [coeff_X,ht,eq_comm]

theorem change_bound [Nontrivial R] (u : R) : bound 1 (C X - CC u * X : R[X][Y]) := by
  intro t
  rw [coeff_sub, CC, coeff_C_mul]
  by_cases ht : t = 0
  · simp [ht]
  by_cases ht' : t = 1
  · simp [ht']
  simp [coeff_C,coeff_X,ht,Ne.symm ht']

noncomputable def shear (P : ℤ[X][Y]) : (ℤ[X])[X][Y] :=
  ∑ j ∈ P.support, (∑ i ∈ (P.coeff j).support,
    CC (C ((P.coeff j).coeff i)) * (C X - CC X * X) ^ i) * X ^ j

theorem total {P : ℤ[X][Y]} (hp : bound a P) : bound a (shear P) := by
  apply sum_bound
  intro t ht
  have hh := hp t (mem_support_iff.mp ht)
  have hd : bound (P.coeff t).natDegree (∑ i ∈ (P.coeff t).support,
      CC (C ((P.coeff t).coeff i)) * (C X - CC X * X) ^ i : (ℤ[X])[X][Y]) := by
    apply sum_bound
    intro i hi s hs
    have h := (mul_bound (const_bound _) (pow_bound (change_bound _) i)) s hs
    rw [zero_add] at h
    exact h.trans (le_natDegree_of_ne_zero (mem_support_iff.mp hi))
  intro j hj
  exact ((mul_bound hd (pow_bound var_bound t)) j hj).trans (by omega)

theorem read (P : ℤ[X][Y]) (x y : ℤ) :
    (shear P).evalEval (C x + X * C y) (C y) = C (P.evalEval x y) := by
  simp only [shear,evalEval_finsetSum,evalEval_mul,evalEval_pow,evalEval_sub,
    evalEval_C,eval_X,evalEval_X,eval_C,add_sub_cancel_right]
  rw [evalEval, eval_eq_sum (p := P), Polynomial.sum_def, eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul,eval_pow,eval_C,eval_eq_sum,Polynomial.sum_def,map_mul,map_sum,map_pow]
  simp [map_mul,map_pow]

theorem candidate (P : ℤ[X][Y]) (m n : ℕ) :
    (shear P).evalEval (line m n) (C n) = C (P.evalEval (m : ℤ) (n : ℤ)) := by
  rw [line,mul_comm (C _)]
  exact read P m n

theorem fixed (P : ℤ[X][Y]) (z : ℕ × ℕ) :
    (shear P).evalEval (root z) (C (-z.2 : ℤ)) = C (P.evalEval (-(z.1 : ℤ)) (-(z.2 : ℤ))) := by
  convert read P (-z.1) (-z.2) using 2
  simp only [root,line,map_neg]
  ring

end Erdos677.AnchorShear
