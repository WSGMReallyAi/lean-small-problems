module

public import LeanSmallProblems.TopKVoting.SparseObstruction

/-! # A quantitative reduction for the actual free-block objective -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseFive
open SparseBlock SparseTerminal SparseDescent SparseObstruction SparseEdges SparseEnvelope
open SparseGreedy SparseGate

variable {B : Block}

lemma inequality (G : Prices B 1) (hW : 2 ≤ B.W) (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    14 * B.W + (max (3-B.W) 0)^2 + 2*((∑ a, G.q a) - (B.W-1))^2 +
      penalty 1 B.W ≤ 4 * B.E + 4 * B.b + 15 + 2*edges G.S G.q := by
  have hc := charge G (by norm_num) (by linarith) f hf
  unfold penalty
  rcases le_total B.W 3 with ht|ht
  · rw [max_eq_left (by linarith : 0 ≤ 3-B.W),max_eq_right (by linarith : B.W - 3*1 ≤ 0)]
    linarith only [hc]
  rw [max_eq_right (by linarith : 3-B.W ≤ 0),max_eq_left (by linarith : 0 ≤ B.W - 3*1)]
  linarith only [hc]

theorem obstruction (G : Prices B 1) (f : B.A) (hf : ∀ i, 0 < B.key i f)
    (he : 4 * B.E + 4 * B.b + 15 * B.T < 14 * B.W) :
    4 - Real.sqrt 2 < B.W ∧
    ∃ (v : B.V → ℝ) (y : B.A → ℝ), (∀ i, 0 ≤ v i ∧ v i ≤ B.w i) ∧
      (∀ a, 0 ≤ y a ∧ y a ≤ G.q a) ∧ Fits G.S G.P v 1 y ∧ 2 < (∑ i, v i) ∧
      penalty 1 (∑ i, v i) < 2 * edges G.S y ∧ Covered G.S G.P v y 1 ∧ 5 ≤ #(voters v) := by
  have hw : 4 - Real.sqrt 2 < B.W := lt_of_not_ge fun h => he.not_ge (small h f hf)
  have hw2 : 2 ≤ B.W := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : penalty 1 B.W < 2 * edges G.S G.q := by
    have ht := B.T1 (by linarith)
    linarith only [inequality G hw2 f hf,he,ht,sq_nonneg (max (3-B.W) 0),
      sq_nonneg ((∑ a, G.q a) - (B.W-1))]
  obtain ⟨v,y,hv,hy,hfit,hl,he',hc⟩ :=
    SparseDescent.reduce G.history B.w0 G.q0 G.fits (by norm_num) (by simpa [Block.W] using hw2) hb
  have hn := SparseObstruction.count G.history (fun i => (hv i).1) (fun a => (hy a).1)
    hfit (by norm_num) hl.le hc
  exact ⟨hw,v,y,hv,hy,hfit,by simpa using hl,he',hc,hn⟩

theorem four (h4 : #(voters B.w) ≤ 4) (f : B.A) (hf : ∀ i, 0 < B.key i f) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 * B.T := by
  by_contra! he
  obtain ⟨G⟩ := prices B (by norm_num : (0:ℝ) ≤ 1)
  obtain ⟨_,v,_,hv,_,_,_,_,_,hn⟩ := obstruction G f hf he
  have hs : voters v ⊆ voters B.w := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (hv i).2⟩
  exact Nat.not_succ_le_self 4 (hn.trans ((card_le_card hs).trans h4))

theorem four_one (h4 : #(voters B.w) ≤ 4) (ht : B.T = 1) :
    14 * B.W ≤ 4 * B.E + 4 * B.b + 15 := by
  obtain ⟨f,hf⟩ := universal_of_one ht
  simpa [ht] using four h4 f hf

end TopKVoting.SparseFive
