module

public import LeanSmallProblems.TopKVoting.StairNecessary
public import LeanSmallProblems.TopKVoting.StairSufficient

/-! # Exact optima, with the whole price vector and deficit reoptimized -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.StairOpt
open SparseBlock SparseOffers SparseCoalitions SparseFine StairNumbers StairReports StairLevel
open StairNecessary

variable {k R p q : ℕ} {δ : ℝ}

def opt (k R p : ℕ) : ℝ :=
  W k R ^ 2 - W k R * (R - 1 : ℝ) * r k + W k R * (max ((R:ℝ) - 1 - p) 0 * b k p)

lemma attain (hk : 0 < k) (R p : ℕ) (δ) :
    score hk (StairSufficient.prices k R p δ) = value k R p δ := by
  rw [score_eq,StairSufficient.total hk,mass]
  simp only [StairSufficient.retained,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,value]

theorem fixed (hk : 0 < k) (hR : 0 < R) (hp : 0 < p) (hp' : p ≤ 2 * k)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsGreatest {y | ∃ g, Level (B hk R) p g δ ∧ score hk g = y} (value k R p δ) := by
  refine ⟨⟨_,StairSufficient.level hk hR hp hδ h1,attain hk R p δ⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact StairNecessary.upper hR hp hp' hg

theorem fixed_full (hk : 0 < k) (hR : 0 < R) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsGreatest {y | ∃ g, Full (B hk R) g δ ∧ score hk g = y} (value k R (2 * k) δ) := by
  refine ⟨⟨_,StairSufficient.full hk hR hδ h1,attain hk R (2*k) δ⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact StairNecessary.upper hR (by omega) le_rfl (trunc hg _)

lemma rewrite_value (k R p : ℕ) (δ : ℝ) :
    value k R p δ = W k R ^ 2 - W k R * (R - 1 : ℝ) * r k +
      W k R * (((R : ℝ) - 1) * extra k p δ - δ) := by
  unfold value W kept
  ring

lemma optimize (hk : 0 < k) (hR : 0 < R) (hp : 0 < p) (hδ : 0 ≤ δ) :
    value k R p δ ≤ opt k R p := by
  rw [rewrite_value,opt]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (wpos hk hR).le)
  have ht := mul_le_mul (le_max_left ((R:ℝ)-1-p) 0)
    (show extra k p δ ≤ b k p from min_le_left _ _) (e0 hk hδ p) (le_max_right _ _)
  linarith only [ep hp k δ,ht]

lemma maximizing (hk : 0 < k) (R : ℕ) (hp : 0 < p) (hp' : p ≤ 2 * k) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 ∧ value k R p δ = opt k R p := by
  by_cases h : (R:ℝ) - 1 - p ≤ 0
  · refine ⟨0,le_rfl,zero_le_one,?_⟩
    rw [rewrite_value,opt,max_eq_right h,extra,zero_div,min_eq_right (bpos hk p).le]; ring
  refine ⟨(p:ℝ)*b k p,mul_nonneg (by positivity) (bpos hk p).le,pb hk hp',?_⟩
  rw [rewrite_value,opt,max_eq_left (le_of_not_ge h),extra,
    mul_div_cancel_left₀ _ (show (p:ℝ) ≠ 0 by positivity),min_self]
  ring

theorem level (hk : 0 < k) (hR : 0 < R) (hp : 0 < p) (hp' : p ≤ 2 * k) :
    IsGreatest {y | ∃ g δ, Level (B hk R) p g δ ∧ score hk g = y} (opt k R p) := by
  obtain ⟨d,hd,hd',he⟩ := maximizing hk R hp hp'
  refine ⟨⟨_,_,StairSufficient.level hk hR hp hd hd',(attain hk R p d).trans he⟩,?_⟩
  rintro _ ⟨g,δ,hg,rfl⟩
  exact (StairNecessary.upper hR hp hp' hg).trans (optimize hk hR hp (interval none hp hg).1)

/-- This uses the original all-zero flow certificate, with no cutoff on the tests. -/
theorem full (hk : 0 < k) (hR : 0 < R) :
    IsGreatest {y | ∃ g, Common (B hk R) true (fine (B hk R)) (B hk R).w 1 g ∧
      score hk g = y} (opt k R (2 * k)) := by
  have hp : 0 < 2*k := by omega
  obtain ⟨d,hd,hd',he⟩ := maximizing hk R hp le_rfl
  refine ⟨⟨_,(StairSufficient.full hk hR hd hd').2,(attain hk R _ d).trans he⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  let δ := (B hk R).W - ∑ a, g a
  have hf : Full (B hk R) g δ := ⟨by unfold δ; ring,hg⟩
  exact (level hk hR hp le_rfl).2 ⟨g,δ,trunc hf _,rfl⟩

theorem strict (hk : 0 < k) (h : p < q) (hR : p + 1 < R) :
    opt k R q < opt k R p := by
  unfold opt
  have hp : 0 < (R:ℝ)-1-p := by
    have : (p:ℝ)+1 < R := by exact_mod_cast hR
    linarith
  have hq : (p:ℝ) < q := by exact_mod_cast h
  rw [max_eq_left hp.le]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (max_lt (by linarith) hp) (b_mono hk h.le) (le_max_right _ _) (bpos hk p))
      (wpos hk (by omega))) _

theorem hierarchy (hk : 0 < k) (hp : 0 < p) (hp' : p < 2 * k) :
    ∃ g δ, Level (B hk (2 * k + 2)) p g δ ∧
      ∀ g', Common (B hk (2 * k + 2)) true (fine (B hk (2 * k + 2))) (B hk (2 * k + 2)).w 1 g' →
        score hk g' < score hk g := by
  obtain ⟨g,d,hg,he⟩ := (level hk (show 0 < 2*k+2 by omega) hp hp'.le).1
  refine ⟨g,d,hg,fun g' hg' => ?_⟩
  rw [he]
  exact lt_of_le_of_lt ((full hk (show 0 < 2*k+2 by omega)).2 ⟨g',hg',rfl⟩)
    (strict hk hp' (by omega))

end TopKVoting.StairOpt
