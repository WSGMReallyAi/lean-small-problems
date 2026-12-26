module

public import LeanSmallProblems.TopKVoting.SparsePrices
public import LeanSmallProblems.TopKVoting.SparseSigned

/-! # Applying simultaneous cuts to an unbalanced block

The same vector of demands works across the entire common-radius matrix.
Any name present on every ballot may serve as a reference, at any rank.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTerminal
open SparseBlock SparseGate

variable (P : Block)

def names (a : P.A) := univ.filter fun i => 0 < P.key i a
def rank (i : P.V) (a : P.A) := univ.sup (P.key i) - P.key i a
def mass (a : P.A) := ∑ i ∈ names P a, P.w i

lemma mem_names (a : P.A) (i : P.V) : i ∈ names P a ↔ 0 < P.key i a := by simp [names]

lemma rank_le (i : P.V) (a b : P.A) : rank P i a ≤ rank P i b ↔ P.key i b ≤ P.key i a := by
  have ha : P.key i a ≤ univ.sup (P.key i) := Finset.le_sup (mem_univ a)
  have hb : P.key i b ≤ univ.sup (P.key i) := Finset.le_sup (mem_univ b)
  unfold rank
  omega

lemma column (a : P.A) : P.b + mass P a ≤ ∑ s, P.x s a := by
  simpa only [mass,names,Block.b,sum_filter,mul_ite,mul_one,mul_zero] using P.col a

lemma front (s : P.A) : SparseSigned.Front (R := names P) (k := rank P) s
    (P.x s) (fun i => P.I i s) := by
  intro i a hi he
  have hn := (mem_names _ _ _).mp hi
  apply P.front _ _ _ hn
  rcases he with he|he
  · rw [mem_names] at he
    omega
  exact (rank_le _ _ _ _).mp he

lemma energy :
    P.E = (∑ s, ∑ i, P.w i * P.I i s) - P.W * P.b := by
  simp only [Block.E,Block.b,Block.W,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum]

abbrev Prices (h : ℝ) := Gate (names P) (rank P) P.w h

theorem prices {h : ℝ} (hh : 0 ≤ h) : Nonempty (Prices P h) :=
  SparsePrices.exists_gate P.w0 hh _ _

variable {P} {h : ℝ} (G : Prices P h)

lemma weighted_col :
    (∑ a, G.q a) * P.b + (∑ a, G.q a * mass P a) ≤ ∑ s, ∑ a, G.q a * P.x s a := by
  have he := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (column P a) (G.q0 a)
  rw [sum_comm]
  simpa only [mul_add,sum_add_distrib,← sum_mul,mul_sum] using he

/-- The level can be chosen separately for each zero. -/
theorem certificate (hh : 0 < h) (H : P.A → ℝ)
    (room : ∀ s i, P.I i s < H s → 0 < P.key i s ∧ H s - P.I i s ≤ P.p s) :
    (P.W - ∑ a, G.q a) * ((∑ s, H s) - P.b) + (∑ a, G.q a * mass P a) ≤
      P.E + h * P.b := by
  have he := sum_le_sum (s := univ) fun s _ =>
    SparseSigned.row G s (P.x s) (fun i => P.I i s) (H s) (P.p s) P.w0 hh (P.p0 s)
      (front P s) fun i hi =>
        ⟨(mem_names _ _ _).mpr (room s i hi).1,(room s i hi).2⟩
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at he
  change (P.W - ∑ a, G.q a) * (∑ s, H s) + _ ≤ _ + h * P.b at he
  rw [energy]
  linarith only [he,weighted_col G]

theorem common (hh : 0 < h) (hW : h ≤ P.W) (f : P.A) (hf : ∀ i, 0 < P.key i f) :
    P.W^2 - (∑ a, G.q a * (P.W - mass P a)) ≤ P.E + h * P.b := by
  have he := certificate G hh (fun s => P.x s f) (by
    intro s i hi
    have hv := P.ref i s f (hf i)
    exact ⟨(hf i).trans (lt_of_not_ge (fun hle => hi.not_ge (P.front i s f (hf i) hle))),
      by linarith only [hv]⟩)
  have hfW : mass P f = P.W := by simp [mass,names,Block.W,hf]
  have hc := column P f
  rw [hfW] at hc
  have hQ : h + ∑ a, G.q a ≤ P.W := G.total P.w0 hh hW
  have hn : 0 ≤ P.W - ∑ a, G.q a := by linarith only [hh,hQ]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  nlinarith only [he,mul_le_mul_of_nonneg_left hc hn]

theorem active (hh : 0 < h) (hW : h ≤ P.W) (f : P.A) (hf : ∀ i, 0 < P.key i f) :
    P.W^2 - (∑ a, G.q a * (P.W - (∑ i ∈ G.S a, P.w i))) ≤ P.E + h * P.b := by
  refine le_trans (sub_le_sub_left (sum_le_sum fun a _ => ?_) _) (common G hh hW f hf)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (sum_le_sum_of_subset_of_nonneg (G.sub a) fun i _ _ => P.w0 i) _) (G.q0 a)

theorem universal_of_one (ht : P.T = 1) : ∃ f, ∀ i, 0 < P.key i f := by
  classical
  have ha : ∃ a, 0 < P.u a := by
    by_contra! hn
    have he : P.T ≤ 0 := sum_nonpos fun a _ => hn a
    linarith
  obtain ⟨a,ha⟩ := ha
  refine ⟨a,fun i => ?_⟩
  by_contra hn
  have he : ∑ b, (if 0 < P.key i b then P.u b else 0) < P.T := by
    refine sum_lt_sum (fun b _ => ?_) ⟨a,mem_univ _,by simp [hn,ha]⟩
    split <;> first | exact le_rfl | exact P.u0 b
  exact (he.trans_eq ht).not_ge (P.cover i)

end TopKVoting.SparseTerminal
