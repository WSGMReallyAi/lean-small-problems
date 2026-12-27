module

public import LeanSmallProblems.TopKVoting.SparseOffers

/-! # From an affine convex family to a conic price certificate

When one attainable point has strictly positive output, a lower bound
under nonnegative outputs is equivalent to a single vector of prices.
The origin need not belong to the original family.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseMargin
open SparseOffers

variable {A : Type} {K : Set (Offer A)}

lemma normalize (hc : Convex ℝ K) {z : Offer A} (hz : Mix K z) :
    z = 0 ∨ ∃ a : ℝ, 0 < a ∧ ∃ y ∈ K, z = a • y := by
  induction hz with
  | zero => exact Or.inl rfl
  | atom hy => exact Or.inr ⟨1,one_pos,_,hy,(one_smul ..).symm⟩
  | @scale y a ha _ ih =>
    rcases ih with rfl|⟨b,hb,v,hv,rfl⟩
    · left; exact smul_zero _
    rcases ha.eq_or_lt with rfl|h
    · left; exact zero_smul ..
    exact Or.inr ⟨a*b,mul_pos h hb,v,hv,smul_smul ..⟩
  | @plus y z _ _ ih ih' =>
    rcases ih with rfl|⟨a,ha,u,hu,rfl⟩
    · simpa only [zero_add] using ih'
    rcases ih' with rfl|⟨b,hb,v,hv,rfl⟩
    · rw [add_zero]
      exact Or.inr ⟨a,ha,u,hu,rfl⟩
    have hp := add_pos ha hb
    have he : a/(a+b) + b/(a+b) = 1 := by rw [← add_div,div_self hp.ne']
    refine Or.inr ⟨a+b,hp,_,hc hu hv (div_nonneg ha.le hp.le) (div_nonneg hb.le hp.le) he,?_⟩
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

theorem exact [Fintype A] (hc : Convex ℝ K) (hs : ∃ z ∈ K, ∀ a, 0 < z.1 a) :
    (∀ z ∈ K, (∀ a, 0 ≤ z.1 a) → 0 ≤ z.2) ↔ ∃ g, Priced K g := by
  constructor
  · intro h
    have hl : Lower K 0 0 := by
      intro z hz ht
      rcases normalize hc hz with rfl|⟨a,ha,y,hy,rfl⟩
      · exact le_rfl
      exact mul_nonneg ha.le (h _ hy fun i => nonneg_of_mul_nonneg_right (ht i) ha)
    obtain ⟨g,hg,_⟩ := (exact_iff hs ⟨0,.zero,le_rfl⟩).mp hl
    exact ⟨g,hg⟩
  rintro ⟨g,hg⟩ z hz ht
  exact (sum_nonneg fun a _ => mul_nonneg (hg.1 a) (ht a)).trans (hg.2 z hz)

end TopKVoting.SparseMargin
