module

public import LeanSmallProblems.TopKVoting.SparseScaleRate

/-! # A stronger energy estimate without a bound on the number of votes -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSpan
open SparseBlock SparseTerminal SparseGraphRate SparseEdges SparseGate

variable {B : Block} {b h : ℝ}

theorem bound (hh : 0 < h) (hb : 0 < b) (hbh : b ≤ h) (hW : B.W = b + 2 * h)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    2 * B.W^2 ≤ 2 * (B.E + h * B.b) + (B.W-h)^2 +
      b^2 * (1/2 + 2*h/(b+h) * (constant - 1/2)) := by
  obtain ⟨G⟩ := prices B hh.le
  have he := SparseEnvelope.charge G hh (by linarith) f hf
  have hd := SparseScaleRate.small G.history B.w0 G.q0 G.fits hh hb hbh hW
  linarith only [he,hd,sq_nonneg ((∑ a, G.q a) - (B.W-h))]

theorem triple (hh : 0 < h) (hW : B.W = 3 * h)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    (7 - constant/2) * h^2 ≤ B.E + h * B.b := by
  have he := bound hh hh le_rfl (show B.W = h + 2*h by linarith) f hf
  rw [hW,show 2*h/(h+h) = 1 by rw [two_mul,div_self (by positivity)]] at he
  linarith only [he]

theorem at_three (ht : B.T = 1) (hw : B.W = 3) :
    6667145/1000000 < B.E + B.b := by
  obtain ⟨f,hf⟩ := universal_of_one ht
  have he := triple (by norm_num : (0:ℝ) < 1) (by linarith : B.W = 3*1) f hf
  linarith only [he,constant_lt]

lemma test (hb : 0 ≤ b) (hs : b ≤ 609 / 1000) :
    4*(constant-1/2)*b^2 ≤ (1+b)*(1-b)^2 := by
  have hr := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤
    (1+b)*(1-609/1000) + (1+b)*(1-b) - (1-609/1000)^2 by
      nlinarith [mul_nonneg (show 0 ≤ 1+b by positivity) (show 0 ≤ 1-b by linarith)])
  have ht := mul_le_mul_of_nonneg_right constant_lt.le (sq_nonneg b)
  have hw : b^2 ≤ (609/1000)^2 := by nlinarith
  linarith only [hr,ht,hw]

theorem sufficient (hb : 0 < b) (hbh : b ≤ 1)
    (hW : B.W = b + 2) (f : B.A) (hf : ∀ i, 0 < B.key i f)
    (hs : 4 * (constant - 1 / 2) * b ^ 2 ≤ (1 + b) * (1 - b) ^ 2) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  have he := bound one_pos hb hbh (by linarith : B.W = b + 2*1) f hf
  have ht := B.T1 (by linarith)
  have hd : b^2 * (1/2 + 2*1/(b+1) * (constant - 1/2)) ≤ (b^2 + (1-b)^2)/2 := by
    field_simp
    linarith only [hs]
  rw [hW] at he ⊢
  linarith only [he,ht,hd]

theorem small (hw : B.W ≤ 2609 / 1000)
    (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  rcases le_or_gt B.W 2 with he|he
  · apply SparseEnvelope.small _ f hf
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact sufficient (sub_pos.mpr he) (by linarith) (by ring) f hf
    (test (sub_nonneg.mpr he.le) (by linarith))

theorem small_one (ht : B.T = 1) (hw : B.W ≤ 2609 / 1000) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  obtain ⟨f,hf⟩ := universal_of_one ht
  exact small hw f hf

end TopKVoting.SparseSpan
