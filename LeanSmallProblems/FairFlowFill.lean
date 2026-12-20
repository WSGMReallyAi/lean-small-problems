module

public import LeanSmallProblems.FairCover
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Fintype.BigOperators

/-! Tradeable quantities outside an agent's distinguished set of goods. -/
@[expose] public section
namespace FairMany
open Set Function

variable {A G V : Type*} [LinearOrder V] {X : A → Set G}
  {u : A → Set G → V} {K : A → Set G}

/-- Retaining the distinguished goods and the total size suffices.
Different people may have different distinguished sets. -/
def CoreMonotone (u : A → Set G → V) (K : A → Set G) : Prop :=
  ∀ i B C, B ∩ K i ⊆ C → B.ncard ≤ C.ncard → u i B ≤ u i C

variable [Fintype A] [Finite G]

lemma Feasible.sum_sizes (p : Feasible X) :
    ∑ i, (X i).ncard = (⋃ i, X i).ncard := by
  rw [ncard_iUnion_of_finite (fun _ ↦ toFinite _) (fun _ _ ne ↦
    disjoint_left.mpr (fun _ x y ↦ ne (p x y))),finsum_eq_sum_of_fintype]

lemma Partitioned.sum_sizes (p : Partitioned X) :
    ∑ i, (X i).ncard = Nat.card G := by
  rw [p.1.sum_sizes,show (⋃ i, X i) = univ from
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr (p.2 x),ncard_univ]

/-- Fill all the remaining slots simultaneously, without modifying any
of the already assigned bundles. -/
lemma Feasible.fill_sizes (p : Feasible X) (n : A → ℕ)
    (lo : ∀ i, (X i).ncard ≤ n i) (cap : ∑ i, n i ≤ Nat.card G) :
    ∃ Y, Feasible Y ∧ (∀ i, X i ⊆ Y i) ∧ ∀ i, (Y i).ncard = n i := by
  classical
  let R := (⋃ i, X i)ᶜ
  let d i := n i - (X i).ncard
  let := Fintype.ofFinite R
  have h : Fintype.card (Σ i, Fin (d i)) ≤ Fintype.card R := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_sigma,
      Nat.card_coe_set_eq]
    simp only [Nat.card_fin]
    have eq : (∑ i, d i) + (∑ i, (X i).ncard) = ∑ i, n i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (lo i)
    rw [p.sum_sizes] at eq
    have : R.ncard + (⋃ i, X i).ncard = Nat.card G := ncard_compl_add_ncard _
    omega
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le h
  let f (i) (j : Fin (d i)) := (e ⟨i,j⟩).val
  have fresh (i j) (t : Fin (d i)) : f i t ∉ X j :=
    fun a ↦ (e ⟨i,t⟩).property (mem_iUnion.mpr ⟨j,a⟩)
  have inj {i j} {s : Fin (d i)} {t : Fin (d j)} (eq : f i s = f j t) :
      (⟨i,s⟩ : Σ i, Fin (d i)) = ⟨j,t⟩ := e.injective (Subtype.ext eq)
  refine ⟨fun i ↦ X i ∪ range (f i),?_,fun _ ↦ subset_union_left,?_⟩
  · intro i j x a b
    rcases a with a|⟨s,rfl⟩
    · rcases b with b|⟨t,rfl⟩
      · exact p a b
      exact False.elim (fresh _ _ _ a)
    rcases b with b|⟨t,h⟩
    · exact False.elim (fresh _ _ _ b)
    exact congrArg Sigma.fst (inj h.symm)
  intro i
  have dis : Disjoint (X i) (range (f i)) :=
    disjoint_left.mpr (by rintro _ a ⟨t,rfl⟩; exact fresh _ _ _ a)
  have one : Injective (f i) := fun _ _ eq ↦ by simpa using inj eq
  rw [ncard_union_eq dis,← image_univ,ncard_image_of_injective _ one,ncard_univ,
    Nat.card_fin]
  exact Nat.add_sub_of_le (lo i)

/-- Hypothetical bundles of different agents may overlap outside
their distinguished parts. Only the total size matters there. -/
theorem CoreMonotone.realize (r : CoreMonotone u K) (Y : A → Set G)
    (p : Feasible (fun i ↦ Y i ∩ K i)) (cap : ∑ i, (Y i).ncard ≤ Nat.card G) :
    ∃ Z, Feasible Z ∧ (∀ i, u i (Y i) ≤ u i (Z i)) ∧ ∀ i, (Z i).ncard = (Y i).ncard := by
  obtain ⟨Z,f,s,n⟩ := p.fill_sizes _ (fun i ↦ ncard_inter_le_ncard_left _ _) cap
  exact ⟨Z,f,fun i ↦ r i _ _ (s i) (n i).ge,n⟩

end FairMany
