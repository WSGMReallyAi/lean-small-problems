module

public import LeanSmallProblems.TopKVoting.SparseIntegral

/-! # A signed prefix inequality for a common row of radii

A common level H is allowed whenever every positive shortfall is at
most the reference p and every such voter reports s. This includes
the radius of any name present on every ballot, at any position.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSigned
open SparseGate

variable {A V : Type} [Fintype A] [Fintype V] {R : A → Finset V}
  {k : V → A → ℕ} {w : V → ℝ} {h : ℝ} (G : Gate R k w h)
  (s : A) (X : A → ℝ) (I : V → ℝ) (H p : ℝ)

def Front := ∀ i a, i ∈ R a → (i ∉ R s ∨ k i a ≤ k i s) → X a ≤ I i

theorem surplus (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (front : Front (R := R) (k := k) s X I) :
    (∑ a, G.q a * max (X a - H) 0) ≤ ∑ i, w i * max (I i - H) 0 := by
  apply SparseIntegral.simple G.q (fun a => X a - H) w (fun i => I i - H)
  intro z _
  simpa only [le_sub_iff_add_le] using G.tail hw hh s X I front (z+H)

theorem shortage (hp : 0 ≤ p) (front : Front (R := R) (k := k) s X I)
    (room : ∀ i, I i < H → i ∈ R s ∧ H - I i ≤ p) :
    (∑ i, w i * max (H - I i) 0) ≤ (∑ a, G.q a * max (H - X a) 0) + h * p := by
  rw [← max_eq_left hp]
  apply SparseIntegral.compare w (fun i => H - I i) G.q (fun a => H - X a)
  intro z hz
  let B := univ.filter fun i => z ≤ H - I i
  let L := univ.filter fun a => z ≤ H - X a
  have hb (i) (hi : i ∈ B) := (mem_filter.mp hi).2
  have hs (i) (hi : i ∈ B) := room i (sub_pos.mp (hz.trans_le (hb i hi)))
  change (∑ i ∈ B, w i) ≤ (∑ a ∈ L, G.q a) + if z ≤ p then h else 0
  rcases B.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,sum_empty]
    by_cases hzp : z ≤ p
    · rw [ite_eq_left hzp,add_comm]
      have hc := G.pay s ∅ (empty_subset _)
      have hem : prefixSet R k s (∅ : Finset V) = ∅ := by ext; simp [mem_prefix]
      rw [hem,sum_empty,sum_empty,add_zero] at hc
      exact add_nonneg hc (sum_nonneg fun a _ => G.q0 a)
    rw [ite_eq_right hzp,add_zero]
    exact sum_nonneg fun a _ => G.q0 a
  have sub : prefixSet R k s B ⊆ L := by
    intro a ha
    obtain ⟨j,hj,hja,hk⟩ := mem_prefix.mp ha
    exact mem_filter.mpr ⟨mem_univ _, (hb j hj).trans
      (sub_le_sub_left (front _ _ hja (Or.inr hk)) H)⟩
  rw [ite_eq_left ((hb i hi).trans (hs i hi).2),add_comm]
  exact (G.pay s B (fun j hj => (hs j hj).1)).trans
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub fun a _ _ => G.q0 a))

lemma split_sum (v Y : A → ℝ) (H : ℝ) :
    (∑ a, v a * max (Y a - H) 0) - (∑ a, v a * max (H - Y a) 0) =
      (∑ a, v a * Y a) - (∑ a, v a) * H := by
  rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  rcases le_total H (Y a) with he|he
  · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)]
    ring
  rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he)]
  ring

theorem row (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (hp : 0 ≤ p)
    (front : Front (R := R) (k := k) s X I)
    (room : ∀ i, I i < H → i ∈ R s ∧ H - I i ≤ p) :
    ((∑ i, w i) - ∑ a, G.q a) * H + (∑ a, G.q a * X a) ≤
      (∑ i, w i * I i) + h * p := by
  linarith only [split_sum G.q X H,split_sum w I H,surplus G s X I H hw hh front,
    shortage G s X I H p hp front room]

theorem common (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (hp : 0 ≤ p)
    (front : Front (R := R) (k := k) s X I)
    (f : A) (hf : ∀ i, i ∈ R f) (href : ∀ i, X f - p ≤ I i) :
    ((∑ i, w i) - ∑ a, G.q a) * X f + (∑ a, G.q a * X a) ≤
      (∑ i, w i * I i) + h * p := by
  apply row G s X I _ _ hw hh hp front
  intro i hi
  exact ⟨by by_contra he; exact hi.not_ge (front _ _ (hf i) (Or.inl he)),by linarith [href i]⟩

end TopKVoting.SparseSigned
