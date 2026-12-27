module

public import LeanSmallProblems.TopKVoting.StairOpt

/-! # Exact worst margin of the hierarchy over the 5/6 support plane -/

@[expose] public section
noncomputable section
namespace TopKVoting.StairMargin
open SparseBlock SparseOffers SparseCoalitions SparseFine StairNumbers StairReports StairOpt

def margin (k R : ℕ) := opt k R (2 * k) - (7 / 2 * W k R - 15 / 4)

variable {k R : ℕ}

lemma lower (hk : 0 < k) (R : ℕ) :
    15 / 4 + W k R * ((R : ℝ) + r k - 7 / 2) ≤ margin k R := by
  unfold margin opt
  have he := mul_nonneg (w0mass hk R)
    (mul_nonneg (le_max_right ((R:ℝ)-1-(↑(2*k:ℕ))) 0) (bpos hk (2*k)).le)
  unfold W at *
  rw [renorm hk] at *
  linarith only [he]

lemma uniform (hk : 0 < k) (hR : 0 < R) : 63 / 100 ≤ margin k R := by
  apply le_trans _ (lower hk R)
  have hr := rpos hk
  have hr' : r k ≤ 1/2 := by linarith only [renorm hk,twoc hk]
  by_cases h : 4 ≤ R
  · have he : 0 ≤ (R:ℝ) + r k - 7/2 := by
      have : (4:ℝ) ≤ R := by exact_mod_cast h
      linarith
    linarith only [mul_nonneg (w0mass hk R) he]
  rw [W,renorm hk]
  rcases (show R = 1 ∨ R = 2 ∨ R = 3 by omega) with rfl|rfl|rfl
  · push_cast
    nlinarith only [hr',sq_nonneg (r k-1/2)]
  · push_cast
    by_cases h1 : k = 1
    · subst k;norm_num [r]
    have h2 : r k ≤ 1/5 := by
      have he : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      rw [r,div_le_iff₀ (by linarith)]
      linarith
    nlinarith only [h2,sq_nonneg (r k-1/5)]
  push_cast
  nlinarith only [hr,sq_nonneg (r k)]

theorem sharp : margin 2 2 = 63 / 100 := by norm_num [margin,opt,W,c,r,b]

theorem safe (hk : 0 < k) (hR : 0 < R) :
    ∃ g, Common (B hk R) true (fine (B hk R)) (B hk R).w 1 g ∧
      7 / 2 * (B hk R).W - 15 / 4 * (B hk R).T + 63 / 100 ≤ score hk g := by
  obtain ⟨g,hg,he⟩ := (full hk hR).1
  refine ⟨g,hg,?_⟩
  rw [StairReports.mass,StairReports.cost,he]
  have hu := uniform hk hR
  unfold margin at hu
  linarith only [hu]

theorem six_ballots : opt 1 3 1 = 18 ∧ opt 1 3 2 = 63 / 4 := by
  norm_num [opt,W,c,r,b]

end TopKVoting.StairMargin
