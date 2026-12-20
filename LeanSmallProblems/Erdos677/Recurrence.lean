module

public import LeanSmallProblems.Erdos677.Diagonal

/-!
# Erdős 677 的有限递推

以间距为多项式变量，利用长度和间距的对称性证明递推在长度处终止。
-/

@[expose] public section
namespace Erdos677.Recurrence
open Finset Polynomial

variable {R : Type} [CommRing R]

def block (k : ℕ) (x d : R) := ∏ i ∈ range k, (x + d - k + 1 + 2 * (i : R))

def f (k d x : R) : ℕ → R
  | 0 => 1
  | 1 => k * d - x
  | j + 2 => (k ^ 2 - ((j : R) + 1) ^ 2) * (d ^ 2 - ((j : R) + 1) ^ 2) * f k d x j -
      (2 * (j : R) + 3) * x * f k d x (j + 1)

def err (k d x A B : R) (j : ℕ) := B * f k d x j - A * f k (-d) x j

theorem step (k d x A B : R) (j : ℕ) :
    err k d x A B (j + 2) =
    (k ^ 2 - ((j : R) + 1) ^ 2) * (d ^ 2 - ((j : R) + 1) ^ 2) * err k d x A B j -
      (2 * (j : R) + 3) * x * err k d x A B (j + 1) := by
  unfold err
  simp only [f]; ring

theorem swap (k d x : R) (j : ℕ) : f k d x j = f d k x j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [f,mul_comm]
  | more j h₁ h₂ => simp only [f,h₁,h₂]; ring

theorem step_zero [IsDomain R] {k d x A B : R} {j : ℕ} (h : err k d x A B j = 0)
    (hd : d ^ 2 = (j : R) ^ 2) {l : ℕ} (hl : j ≤ l) : err k d x A B l = 0 := by
  have hn : err k d x A B (j+1) = 0 := by
    cases j with
    | zero =>
      simp only [err,f] at h ⊢
      simp at hd
      subst_vars
      simp_all [sub_eq_zero]
    | succ j =>
      push_cast at hd
      rw [step,hd,h]
      ring
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction u using Nat.twoStepInduction with
  | zero => exact h
  | one => exact hn
  | more u h₁ h₂ =>
    rw [← add_assoc,step,h₁,add_assoc,h₂]
    ring

private lemma transfer {k j : ℕ} (hj : j ≤ k) (x : ℤ) :
    block k x j = block j x k * block (k-j) x 0 ∧
    block k x (-(j : ℤ)) = block j x (-(k : ℤ)) * block (k-j) x 0 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  constructor
  · unfold block
    rw [add_comm j u,prod_range_add,mul_comm]
    push_cast
    congr 1 <;> apply prod_congr rfl <;> intros <;> ring
  · unfold block
    rw [prod_range_add]
    push_cast
    congr 1 <;> apply prod_congr rfl <;> intros <;> ring

private lemma along (k d : ℤ) (j : ℕ) :
    f k d (d-k+1) (j+1) = (k-j-1) * (d+j+1) * f k d (d-k+1) j := by
  induction j with
  | zero => simp [f]; ring
  | succ j ih =>
    rw [f,ih]
    push_cast
    ring

private lemma top (k : ℕ) (x : ℤ) (hk : 0 < k) :
    err (k : ℤ) (x+k-1) x (block k x (-(x+k-1))) (block k x (x+k-1)) k = 0 := by
  have hb : block k x (-(x+k-1)) = 0 := by
    apply prod_eq_zero (mem_range.mpr (show k-1 < k by omega))
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hf : f (k : ℤ) (x+k-1) x k = 0 := by
    have h := along k (x+k-1) (k-1)
    rw [show x + (k : ℤ) - 1 - k + 1 = x by ring, Nat.sub_add_cancel hk,
      Nat.cast_sub hk] at h
    push_cast at h
    linear_combination h
  rw [err,hb,hf,zero_mul,mul_zero,sub_self]

private lemma f_degree (k x : ℤ) (p : ℤ[X]) (hp : p.natDegree ≤ 1) (j : ℕ) :
    (f (C k) p (C x) j).natDegree ≤ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [f]
  | one =>
    rw [f]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp) (by simp))
  | more j h₁ h₂ =>
    have hu : (p ^ 2 - C ((j : ℤ) + 1) ^ 2).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      rw [natDegree_pow,natDegree_pow,natDegree_C]
      omega
    have he : f (C k) p (C x) (j+2) =
        C (k^2-((j : ℤ)+1)^2) * (p^2-C ((j : ℤ)+1)^2) * f (C k) p (C x) j -
        C ((2*(j : ℤ)+3)*x) * f (C k) p (C x) (j+1) := by simp [f]
    rw [he]
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by
      have := (natDegree_C_mul_le (k^2-((j : ℤ)+1)^2) _).trans hu
      omega)) ((natDegree_C_mul_le _ _).trans (by omega))

private lemma block_degree (k : ℕ) (x : ℤ) (p : ℤ[X]) (hp : p.natDegree ≤ 1) :
    (block k (C x) p).natDegree ≤ k := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range k, 1 := by
      apply sum_le_sum
      intro i _
      rw [show C x + p - k + 1 + 2 * (i : ℤ[X]) = p + C (x - k + 1 + 2 * (i : ℤ)) by
        simp only [map_add,map_sub,map_mul,map_one,map_ofNat,map_natCast]; ring]
      exact (natDegree_add_le _ _).trans (max_le hp (by rw [natDegree_C]; omega))
    _ = _ := by simp

private lemma eval_f (k x d : ℤ[X]) (z : ℤ) (j : ℕ) :
    eval z (f k d x j) = f (eval z k) (eval z d) (eval z x) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [f]
  | one => simp [f]
  | more j h₁ h₂ => simp [f,h₁,h₂]

private lemma eval_block (k : ℕ) (x d : ℤ[X]) (z : ℤ) :
    eval z (block k x d) = block k (eval z x) (eval z d) := by
  simp [block,eval_prod]

theorem swap_neg (k d x : R) (j : ℕ) : f k (-d) x j = f d (-k) x j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [f,mul_comm]
  | more j h₁ h₂ => simp only [f,h₁,h₂]; ring

private noncomputable def cross (k : ℕ) (x : ℤ) (p : ℤ[X]) :=
  block k (C x) p * f (C (k : ℤ)) p (C x) k -
    block k (C x) (-p) * f (C (k : ℤ)) (-p) (C x) k

private theorem reflected (k : ℕ) (d x : ℤ)
    (h : err (k : ℤ) d x (block k x (-d)) (block k x d) k = 0) :
    err (k : ℤ) (-d) x (block k x (- -d)) (block k x (-d)) k = 0 := by
  simp only [err,neg_neg] at h ⊢
  linear_combination -h

/-- 交换长度与间距，先在所有短间距处消去，再作多项式插值。 -/
theorem terminal (k : ℕ) (x : ℤ) (hx : (k : ℤ) < x) (d : ℤ) :
    err (k : ℤ) d x (block k x (-d)) (block k x d) k = 0 := by
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k; simp [err,block,f]
    have short (j : ℕ) (hj : j < k) :
        err (k : ℤ) j x (block k x (-(j : ℤ))) (block k x j) k = 0 := by
      have hh := ih j hj (by omega) k
      obtain ⟨h₁,h₂⟩ := transfer hj.le x
      apply step_zero (j := j) _ rfl hj.le
      rw [err,h₁,h₂,swap (k : ℤ) j,swap_neg (k : ℤ) j]
      unfold err at hh
      linear_combination block (k-j) x 0 * hh
    let a := x + k - 1
    let S := Icc (1 - (k : ℤ)) ((k : ℤ) - 1)
    have ha : a ∉ S := by simp only [S,mem_Icc,a]; omega
    have hb : -a ∉ insert a S := by simp only [mem_insert,S,mem_Icc,a]; omega
    have hc : #(insert (-a) (insert a S)) = 2*k+1 := by
      rw [card_insert_of_notMem hb,card_insert_of_notMem ha]
      unfold S
      rw [Int.card_Icc]
      omega
    have hval (z : ℤ) : eval z (cross k x X) =
        err (k : ℤ) z x (block k x (-z)) (block k x z) k := by
      simp only [cross,eval_sub,eval_mul,eval_block,eval_f,eval_X,eval_neg,eval_C,err]
    have hz : cross k x X = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert (-a) (insert a S))
      · intro z hz
        rw [hval]
        rcases mem_insert.mp hz with rfl | hz
        · exact reflected k a x (top k x (by omega))
        rcases mem_insert.mp hz with he | hz
        · rw [he]; exact top k x (by omega)
        obtain ⟨hl,hu⟩ := mem_Icc.mp hz
        rcases le_total 0 z with h | h
        · simpa only [Int.toNat_of_nonneg h] using short z.toNat (by omega)
        · have he : -((-z).toNat : ℤ) = z := by omega
          simpa only [he] using reflected k ((-z).toNat) x (short (-z).toNat (by omega))
      · rw [hc]
        have hd (p : ℤ[X]) (hp : p.natDegree ≤ 1) :
            (block k (C x) p * f (C (k : ℤ)) p (C x) k).natDegree ≤ k+k :=
          natDegree_mul_le.trans (Nat.add_le_add (block_degree k x p hp)
            (f_degree k x p hp k))
        exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (hd X (by simp))
          (hd (-X) (by simp)))) (by omega)
    rw [← hval,hz,eval_zero]

private lemma block_coeff (k : ℕ) (x : ℤ) : (block k (C x) X).coeff k = 1 := by
  let g (i : ℕ) := X + C (x - (k : ℤ) + 1 + 2 * (i : ℤ))
  have he : block k (C x) X = ∏ i ∈ range k, g i := by
    apply prod_congr rfl
    intro i _
    simp only [g,map_add,map_sub,map_mul,map_one,map_ofNat,map_natCast]
    ring
  have hg (i : ℕ) (_ : i ∈ range k) : (g i).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by rw [natDegree_C]; omega))
  have h := coeff_prod_of_natDegree_le _ _ 1 hg
  rw [card_range,mul_one] at h
  rw [he,h]
  exact prod_eq_one fun i _ ↦ by unfold g; rw [coeff_add,coeff_X_one,coeff_C]; simp

/-- 递推系数在长度处恰是另一段乘积的一个固定整数倍。 -/
theorem proportional (k : ℕ) (x : ℤ) (hx : (k : ℤ) < x) :
    ∃ u : ℤ, ∀ d : ℤ, f (k : ℤ) (-d) x k = u * block k x d := by
  let p := f (C (k : ℤ)) (-X) (C x) k
  let q := block k (C x) X
  let v := p - C (p.coeff k) * q
  have hp : p.natDegree ≤ k := f_degree _ _ _ (by simp) _
  have hq : q.natDegree ≤ k := block_degree _ _ _ (by simp)
  have hv : v = 0 := by
    by_contra hn
    have hh : v.natDegree < k := by
      apply (natDegree_lt_iff_degree_lt hn).mpr
      rw [degree_lt_iff_coeff_zero]
      intro r hr
      unfold v
      rw [coeff_sub,coeff_C_mul]
      rcases hr.eq_or_lt with h | h
      · subst r
        rw [show q.coeff k = 1 from block_coeff k x,mul_one,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
          coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),mul_zero,sub_self]
    let z (i : Fin k) : ℤ := k - 1 - x - 2 * i.val
    have hi : Function.Injective z := by
      intro i j h
      unfold z at h
      exact Fin.ext (by omega)
    apply hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero v hi _ (by simpa using hh)
    intro i
    have hz : block k x (z i) = 0 := by
      apply prod_eq_zero (mem_range.mpr i.isLt)
      unfold z
      ring
    have hz' : 0 < block k x (-(z i)) := by
      apply prod_pos
      intro j _
      unfold z
      omega
    have he := terminal k x hx (z i)
    rw [err,hz,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at he
    have he' := he.resolve_left hz'.ne'
    simp only [v,p,q,eval_sub,eval_mul,eval_C,eval_block,eval_f,eval_neg,eval_X,hz,he']
    ring
  refine ⟨p.coeff k,fun d ↦ ?_⟩
  have he := congrArg (eval d) (sub_eq_zero.mp hv)
  simpa only [p,q,eval_f,eval_neg,eval_X,eval_C,eval_mul,eval_block] using he

/-- 换回区间乘积。允许任意整数中心，只需首项在这里给定。 -/
theorem at_start (k a : ℕ) (x d : ℤ) (he : x + d = 2 * a + k + 1) :
    block k x d = 2 ^ k * (prodI a k : ℤ) := by
  rw [← prod_Ioc_eq_prodI,prod_Ioc_eq_prod_range]
  push_cast
  rw [show (2 : ℤ) ^ k = ∏ _i ∈ range k, (2 : ℤ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [he]
  ring

end Erdos677.Recurrence
