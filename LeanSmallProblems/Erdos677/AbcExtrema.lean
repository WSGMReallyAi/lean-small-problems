module

public import LeanSmallProblems.Erdos677.AbcTransfer
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# 两个不同号的临界值同时脱离较小倍数的整个区间像

只需在闭区间上有两种符号，端点为零。再应用于连续乘积。
-/

@[expose] public section
namespace Erdos677.AbcExtrema
open Set
noncomputable section

def Escapes (f : ℝ → ℝ) (l r A B : ℝ) :=
  ∃ x y, x ∈ Ioo l r ∧ y ∈ Ioo l r ∧ deriv f x = 0 ∧ deriv f y = 0 ∧
    f x < 0 ∧ 0 < f y ∧ x ≠ y ∧
    ∀ z ∈ Icc l r, B * f x < A * f z ∧ A * f z < B * f y

lemma extremes {f : ℝ → ℝ} {l r A B u v : ℝ} (hf : ContinuousOn f (Icc l r))
    (hl : f l = 0) (hr : f r = 0) (hu : u ∈ Icc l r) (hv : v ∈ Icc l r)
    (hs : f u < 0) (ht : 0 < f v) (ha : 0 < A) (hb : A < B) :
    Escapes f l r A B := by
  obtain ⟨x,hx,hX⟩ := isCompact_Icc.exists_isMinOn ⟨u,hu⟩ hf
  obtain ⟨y,hy,hY⟩ := isCompact_Icc.exists_isMaxOn ⟨v,hv⟩ hf
  have h₁ : f x < 0 := (hX hu).trans_lt hs
  have h₂ : 0 < f y := ht.trans_le (hY hv)
  have hi : x ∈ Ioo l r :=
    ⟨hx.1.lt_of_ne (fun h => h₁.ne (h ▸ hl)), hx.2.lt_of_ne (fun h => h₁.ne (h ▸ hr))⟩
  have hj : y ∈ Ioo l r :=
    ⟨hy.1.lt_of_ne (fun h => h₂.ne' (h ▸ hl)), hy.2.lt_of_ne (fun h => h₂.ne' (h ▸ hr))⟩
  refine ⟨x,y,hi,hj,(hX.isLocalMin (Icc_mem_nhds hi.1 hi.2)).deriv_eq_zero,
    (hY.isLocalMax (Icc_mem_nhds hj.1 hj.2)).deriv_eq_zero,h₁,h₂,?_,?_⟩
  · exact fun h => (h₁.trans h₂).ne (congrArg f h)
  intro z hz
  exact ⟨(mul_lt_mul_of_neg_right hb h₁).trans_le (mul_le_mul_of_nonneg_left (hX hz) ha.le),
    (mul_le_mul_of_nonneg_left (hY hz) ha.le).trans_lt (mul_lt_mul_of_pos_right hb h₂)⟩

def poly (k : ℕ) (x : ℝ) := ∏ i ∈ Finset.Ioc 0 k, (x + i)

lemma step (k : ℕ) (x : ℝ) : poly (k+1) x = poly k x * (x + (k + 1 : ℕ)) := by
  simp [poly, Finset.prod_Ioc_succ_top]

lemma signs {k : ℕ} (hk : 3 ≤ k) :
    poly k (-3/2) < 0 ∧ 0 < poly k (-5/2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : Finset.Ioc 0 (3 : ℕ) = {1,2,3} := by
      ext i
      simp
      omega
    norm_num [poly,h]
  | succ n hn ih =>
    have hs : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [step, step n (-5/2)]
    push_cast
    exact ⟨mul_neg_of_neg_of_pos ih.1 (by linarith), mul_pos ih.2 (by linarith)⟩

theorem two {k : ℕ} {A B : ℝ} (hk : 3 ≤ k) (ha : 0 < A) (hb : A < B) :
    Escapes (poly k) (-(k : ℝ)) (-1) A B := by
  have hs : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hf : Continuous (poly k) := by
    unfold poly
    fun_prop
  apply extremes hf.continuousOn _ _ _ _ (signs hk).1 (signs hk).2 ha hb
  · exact Finset.prod_eq_zero (i := k) (Finset.mem_Ioc.mpr ⟨by omega,le_rfl⟩) (by simp)
  · exact Finset.prod_eq_zero (i := 1) (Finset.mem_Ioc.mpr ⟨by omega,by omega⟩) (by simp)
  · constructor <;> linarith
  · constructor <;> linarith

theorem collision {k m n : ℕ} (hk : 3 ≤ k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) :
    Escapes (poly k) (-(k : ℝ)) (-1) (Period.coef n m k) (Period.coef m n k) :=
  two hk (by exact_mod_cast Period.coef_pos n m k)
    (by exact_mod_cast Period.strict (by omega) hm he)

end
end Erdos677.AbcExtrema
