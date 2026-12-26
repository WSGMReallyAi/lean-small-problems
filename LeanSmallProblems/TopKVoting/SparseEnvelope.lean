module

public import LeanSmallProblems.TopKVoting.SparseTerminal
public import LeanSmallProblems.TopKVoting.SparseDegree

/-! # An arbitrary-order lower envelope in the presence of a common name -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseEnvelope
open SparseBlock SparseGreedy SparseEdges SparseDegree SparseTerminal

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

theorem gap (hk : History S P k) (hx : ∀ a, 0 ≤ x a) (hf : Fits S P w h x) :
    2 * (∑ a, x a * ((∑ i, w i) - (∑ i ∈ S a, w i))) +
      ((∑ a, x a) - ((∑ i, w i) - h))^2 ≤
      ((∑ i, w i) - h)^2 + edges S x := by
  have he (a : A) : x a * ((∑ i, w i) - (∑ i ∈ S a, w i)) + x a * (∑ b ∈ P a, x b) ≤
      x a * ((∑ i, w i) - h) := by
    rcases (hx a).eq_or_lt with ha|ha
    · simp [← ha]
    linarith only [mul_le_mul_of_nonneg_left (hf a ha) ha.le]
  have hc := sum_le_sum (s := univ) fun a _ => he a
  rw [sum_add_distrib,← sum_mul] at hc
  have hcost := orient hk hx
  unfold SparseEdges.cost at hcost
  nlinarith only [hc,hcost]

variable {B : Block}

theorem charge (G : Prices B h) (hh : 0 < h) (hW : h ≤ B.W)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    2 * B.W^2 + ((∑ a, G.q a) - (B.W - h))^2 ≤
      2 * (B.E + h * B.b) + (B.W - h)^2 + edges G.S G.q := by
  have hq := active G hh hW f hf
  have hg := gap G.history G.q0 G.fits
  unfold Block.W at hq ⊢
  linarith only [hq,hg]

theorem envelope (hh : 0 < h) (hW : h ≤ B.W)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    2 * B.W^2 ≤ 2 * (B.E + h * B.b) + (B.W - h)^2 + (max (B.W - 2*h) 0)^2 := by
  obtain ⟨G⟩ := prices B hh.le
  have hc := charge G hh hW f hf
  have hd := all_weights G.history B.w0 G.q0 G.fits hh
  change _ ≤ (max (B.W - 2*h) 0)^2 at hd
  linarith only [hc,hd,sq_nonneg ((∑ a, G.q a) - (B.W - h))]

theorem three (hh : 0 < h) (hW : h ≤ B.W) (hW' : B.W ≤ 3 * h)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    2 * B.W^2 ≤ 2 * (B.E + h * B.b) + (B.W - h)^2 + 3/4 * (max (B.W - 2*h) 0)^2 := by
  obtain ⟨G⟩ := prices B hh.le
  have hc := charge G hh hW f hf
  have hd := disjoint_weight G.history B.w0 G.q0 G.fits hh hW'
  change _ ≤ 3/4 * (max (B.W - 2*h) 0)^2 at hd
  linarith only [hc,hd,sq_nonneg ((∑ a, G.q a) - (B.W - h))]

theorem low (hw : B.W ≤ 1) : 14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  rcases B.W0.eq_or_lt with h0|h0
  · linarith only [h0,B.E0,B.b0,B.T0]
  linarith only [hw,B.T1 h0,B.b0,B.E0]

theorem small (hw : B.W ≤ 4 - Real.sqrt 2)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  rcases le_or_gt B.W 1 with hw'|hw'
  · exact low hw'
  have ht := B.T1 (by linarith)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hl : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have he := three (by norm_num : (0:ℝ) < 1) hw'.le (by linarith) f hf
  rcases le_total B.W 2 with h|h
  · rw [max_eq_right (by linarith : B.W - 2*1 ≤ 0)] at he
    nlinarith only [he,ht,sq_nonneg (B.W - 5/2)]
  rw [max_eq_left (by linarith : 0 ≤ B.W - 2*1)] at he
  have hq : 2 ≤ (4-B.W)^2 := by nlinarith only [hs,hw,hl]
  nlinarith only [he,ht,hq]

theorem small_one (ht : B.T = 1) (hw : B.W ≤ 4 - Real.sqrt 2) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  obtain ⟨f,hf⟩ := universal_of_one ht
  exact small hw f hf

theorem at_three (ht : B.T = 1) (hw : B.W = 3) : 53 / 8 ≤ B.E + B.b := by
  obtain ⟨f,hf⟩ := universal_of_one ht
  have he := three (by norm_num : (0:ℝ) < 1) (by linarith) (by linarith) f hf
  rw [hw] at he
  norm_num at he
  linarith

end TopKVoting.SparseEnvelope
