module

public import LeanSmallProblems.FairSharedMarket

/-! One shared good saves a unit over the disjoint union of two
two-agent examples. This strictly lowers the limiting upper bound. -/
@[expose] public section
namespace FairMany
open Set

namespace PairBlock
abbrev Private (k : ℕ) := (Bool × Fin (k+1)) ⊕ Fin (2*k+1)
abbrev Goods (k : ℕ) := Option (Bool × Private k)

variable {k : ℕ}

def tag (g : Bool) (x : Private k) : Goods k := some (g,x)

lemma private_size (k : ℕ) : Nat.card (Private k) = 4*k+3 := by
  simp [Private]
  omega

lemma goods_size (k : ℕ) : Nat.card (Goods k) = 8*k+7 := by
  simp [Goods,Private]
  omega

def block (k : ℕ) (g : Bool) : PairBlock (Goods k) k where
  M := range (tag g)
  W i := range (fun x : Fin (k+1) ↦ tag g (Sum.inl (i,x)))
  z := none
  outside := by simp [tag]
  size := by
    rw [ncard_range_of_injective (by intro x y e; simpa [tag] using e),private_size]
  small i := by
    rw [ncard_range_of_injective (by intro x y e; simpa [tag] using e),Nat.card_fin]
  sub i := by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  apart i := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    simp [tag] at e

theorem four_bad (k : ℕ) {Y : Bool × Bool → Set (Goods k)}
    (p : Partitioned Y) (po : Efficient (utility (block k)) Y)
    (fair : EF k (utility (block k)) Y) : False := by
  refine impossible ?_ (fun _ ↦ rfl) ?_ p po fair
  · intro g
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    simp [tag] at e
  rintro g (_|⟨b,x⟩)
  · exact .inr (.inr rfl)
  by_cases e : b = g
  · subst b; exact .inl ⟨x,rfl⟩
  rw [show b = !g by simp [Bool.eq_not_iff,e]]
  exact .inr (.inl ⟨x,rfl⟩)

/-- The obstruction persists under the weaker observer-specific rule,
even for normalized, integer-valued diminishing returns. -/
theorem four_dr (k : ℕ) :
    ∃ u : Bool × Bool → Set (Goods k) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ EF k u Y := by
  let F : Rule (Bool × Bool) (Goods k) :=
    fun Y C ↦ ∀ i j, ∃ D ⊆ Y j, D.ncard ≤ k ∧ Y j \ D ∈ C i
  have fail : ¬ Passes F := by
    intro h
    obtain ⟨Y,p,po,e⟩ := h.solve (u := utility (block k)) (fun i ↦ (block k i.1).strict i.2)
    exact four_bad k p po e
  rw [cover_iff_dr] at fail
  simp only [not_forall,exists_prop] at fail
  exact fail

end PairBlock

open PairBlock
variable {k n : ℕ}

theorem four_failure (k : ℕ) : ¬ Universal 4 (8*k+7) k := by
  intro h
  obtain ⟨u,hu,_,_,bad⟩ := four_dr k
  obtain ⟨Y,p,po,f⟩ := h.solve (by simp) (goods_size k).le hu
  exact bad ⟨Y,p,po,f.ef⟩

theorem four_upper (k : ℕ) : firstBad 4 k ≤ 8*k+7 :=
  failure_le (four_failure k)

theorem density_four (k : ℕ) : density k ≤ 2*(k : ℝ) + 7/4 := by
  have h := density_le (k := k) (n := 4) (by decide)
  have b : (firstBad 4 k : ℝ) ≤ 8*k+7 := by exact_mod_cast four_upper k
  push_cast at h
  linarith

theorem two_not_minimal (hk : 0 < k) :
    density k < (firstBad 2 k : ℝ) / 2 := by
  rw [firstBad_two hk]
  push_cast
  linarith [density_four k]

end FairMany
