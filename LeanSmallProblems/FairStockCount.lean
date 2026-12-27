module

public import LeanSmallProblems.FairStockLaw

/-! The support of one distribution gives simultaneous lower bounds
on all the loss sets. A small loss set traps the entire support. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]


lemma Law.nonempty (h : Law u p Y v) : (Active v).Nonempty := by
  by_contra e
  have q (i) : v i = 0 :=
    le_antisymm (le_of_not_gt fun a ↦ e ⟨i,a⟩) (h.nonneg i)
  simpa [q] using h.one

theorem Law.floor (h : Law u p Y v) (x : Level u p t X)
    (a : t ≤ (Free Y).ncard) (b : i ∈ Active v) :
    u i (Y i) ≤ u i (X i) :=
  le_of_not_gt fun d ↦ (ne_of_gt (show 0 < v i from b)) (h.zero x a d)

theorem Law.shelf (h : Law u p Y v) (x : Shelf u p t X)
    (a : t ≤ (Free Y).ncard) (b : i ∈ Active v) :
    u i (Y i) ≤ u i (X i) := by
  obtain ⟨l,r,Z,z,d⟩ := x.quoted i
  exact (h.floor z (r.trans a) b).trans d

theorem Law.count (h : Law u p Y v) (x : Level u p t X) :
    Active v ⊆ Fell u X Y ∨ (Free Y).ncard ≤ t + (Active v ∩ Fell u X Y).ncard := by
  classical
  by_cases e : Active v ⊆ Fell u X Y
  · exact Or.inl e
  obtain ⟨j,a,o⟩ := Set.not_subset.mp e
  right
  by_contra! b
  let S := insert j (Active v ∩ Fell u X Y)
  have room : S.ncard + t ≤ (Free Y).ncard := by
    unfold S
    rw [ncard_insert_of_notMem (fun h : j ∈ Active v ∩ Fell u X Y ↦ o h.2)]
    omega
  apply (h.bound x S room).not_gt
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,?_⟩
  · intro i _
    by_cases n : i ∈ S
    · rw [part_mem _ n]
      by_cases d : i ∈ Fell u X Y
      · rw [part_mem _ d]
      rw [part_out _ d]; exact h.nonneg _
    rw [part_out _ n]
    by_cases d : i ∈ Fell u X Y
    · rw [part_mem _ d]
      exact le_of_not_gt fun z ↦ n (Or.inr ⟨z,d⟩)
    rw [part_out _ d]
  rw [part_out _ o,part_mem _ (show j ∈ S from Or.inl rfl)]
  exact a

theorem Law.lower (h : Law u p Y v) (x : Level u p t X) :
    min (Active v).ncard ((Free Y).ncard - t) ≤ (Active v ∩ Fell u X Y).ncard := by
  rcases h.count x with a|b
  · rw [inter_eq_self_of_subset_left a]
    exact min_le_left _ _
  omega

theorem Law.hits (h : Law u p Y v) (x : Level u p t X) (b : t < (Free Y).ncard) :
    (Active v ∩ Fell u X Y).Nonempty := by
  have := h.lower x
  have := (ncard_pos (toFinite _)).mpr h.nonempty
  apply (ncard_pos (toFinite _)).mp
  omega

end FairMany.Tariff
