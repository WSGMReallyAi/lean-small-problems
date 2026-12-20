module

public import LeanSmallProblems.FairPoolWidth
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sigma

/-! Integer demands on an arbitrary finite approval graph. -/
@[expose] public section
namespace FairMany.Access
open Set Function

variable {A G : Type*} {E B : A → Set G} {n : A → ℕ}

def area (E : A → Set G) (S : Finset A) : Set G := {x | ∃ i ∈ S, x ∈ E i}

def Hall (E : A → Set G) (n : A → ℕ) :=
  ∀ S : Finset A, ∑ i ∈ S, n i ≤ (area E S).ncard

lemma Hall.mono (h : Hall E n) {m : A → ℕ} (le : ∀ i, m i ≤ n i) : Hall E m :=
  fun S ↦ (Finset.sum_le_sum fun i _ ↦ le i).trans (h S)

variable [Finite A] [Finite G]

lemma supports (p : Feasible B) (sub : ∀ i, B i ⊆ E i)
    (lo : ∀ i, n i ≤ (B i).ncard) : Hall E n := by
  classical
  let := Fintype.ofFinite A
  intro S
  let D (i : A) := if i ∈ S then B i else ∅
  have see {i x} (t : x ∈ D i) : i ∈ S ∧ x ∈ B i := by simpa [D] using t
  have f : Feasible D := fun _ _ _ v w ↦ p (see v).2 (see w).2
  apply le_trans (Finset.sum_le_sum fun i _ ↦ lo i)
  have a : ∑ i ∈ S, (B i).ncard = ∑ i, (D i).ncard := by
    simp [D,apply_ite Set.ncard]
  rw [a,f.sum_sizes]
  exact ncard_le_ncard (iUnion_subset fun i x t ↦ ⟨i,(see t).1,sub i (see t).2⟩)

theorem hall_iff :
    Hall E n ↔ ∃ B, Feasible B ∧ (∀ i, B i ⊆ E i) ∧ ∀ i, (B i).ncard = n i := by
  classical
  let := Fintype.ofFinite A
  refine ⟨fun h ↦ ?_,fun ⟨_,p,s,t⟩ ↦ supports p s (fun i ↦ (t i).ge)⟩
  let := Fintype.ofFinite G
  let slots := Σ i, Fin (n i)
  let t (a : slots) := (E a.1).toFinset
  have ex : ∃ f : slots → G, Injective f ∧ ∀ a, f a ∈ t a := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp
    intro U
    let S := U.image Sigma.fst
    have sub : U ⊆ S.sigma (fun i ↦ (Finset.univ : Finset (Fin (n i)))) := by
      intro a m
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ m,Finset.mem_univ _⟩
    have size := Finset.card_le_card sub
    rw [Finset.card_sigma] at size
    simp only [Finset.card_univ,Fintype.card_fin] at size
    have inc : area E S ⊆ (U.biUnion t : Set G) := by
      rintro x ⟨i,m,v⟩
      obtain ⟨a,u,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_biUnion.mpr ⟨a,u,by simpa [t] using v⟩
    exact size.trans ((h S).trans ((ncard_le_ncard inc).trans_eq (ncard_coe_finset _)))
  obtain ⟨f,inj,p⟩ := ex
  let g i (j : Fin (n i)) := f ⟨i,j⟩
  refine ⟨fun i ↦ range (g i),?_,?_,?_⟩
  · rintro i j _ ⟨a,rfl⟩ ⟨b,e⟩
    exact congrArg Sigma.fst (inj e.symm)
  · rintro i _ ⟨j,rfl⟩
    simpa [g,t] using p ⟨i,j⟩
  intro i
  have one : Injective (g i) :=
    fun _ _ e ↦ Fin.ext (congrArg (fun a : slots ↦ a.2.val) (inj e))
  rw [ncard_range_of_injective one,Nat.card_fin]

end FairMany.Access
