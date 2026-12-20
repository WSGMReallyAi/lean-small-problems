module

public import LeanSmallProblems.FairPoolLocal

/-! The number of groups to inspect can be bounded in terms of either
the total supply or the maximum saturation capacity of one group. -/
@[expose] public section
namespace FairMany.Pool
open Set Function

variable {A G V I : Type*} [LinearOrder V] [Fintype A] {u : A → Set G → V}
  {P : A → Set G} {C : Set G} {q : A → ℕ} {X Y : A → Set G} {g : A → I} {d : ℕ}

lemma usage_le (j : I) : usage g C q X j ≤ load g q j := by
  classical
  exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _

variable [Finite G]

lemma supply_local (pr : Private P g) (p : Feasible X)
    (test : Tests u P C q g X (C.ncard + 1))
    (y : Feasible Y) (pay : ∀ i, u i (X i) ≤ u i (Y i)) : Flow.Stable u X Y := by
  classical
  let K i := P i ∪ C
  let T := (toFinite C).toFinset
  have sh : Flow.Shared K g T := by
    intro i j x a b ne
    apply (Set.Finite.mem_toFinset _).mpr
    by_contra h
    exact ne (pr (a.resolve_right h) (b.resolve_right h))
  apply Flow.local_to_global sh p _ y pay
  intro S sz Z out f w
  have h : Feasible (fun i ↦ Z i ∩ C) :=
    fun _ _ _ x z ↦ f ⟨x.1,.inr x.2⟩ ⟨z.1,.inr z.2⟩
  have card : T.card = C.ncard := (ncard_eq_toFinset_card C).symm
  apply test S (by omega) Z out _ _ w
  · exact fun _ _ _ x z ↦ f ⟨x.1,.inl x.2⟩ ⟨z.1,.inl z.2⟩
  apply le_trans (b := ∑ i, (Z i ∩ C).ncard)
  · exact Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
  rw [h.sum_sizes]
  exact ncard_le_ncard (iUnion_subset fun _ ↦ inter_subset_right)

theorem efficient_iff [Finite I] (pr : Private P g) (p : Partitioned X)
    (r : Substitutes u P C q) (sep : ∀ i, Disjoint (P i) C)
    (strict : ∀ i, StrictMono (u i)) (bound : ∀ j, load g q j ≤ d) :
    Efficient u X ↔ Tests u P C q g X (min (C.ncard + 1) (width d)) := by
  refine ⟨fun po _ _ _ _ f c w ↦ necessary r sep strict p po f c w,?_⟩
  intro test Y y pay
  have h : Flow.Stable u X Y := by
    rcases le_total (C.ncard + 1) (width d) with t|t
    · rw [min_eq_left t] at test
      exact supply_local pr p.1 test y pay
    rw [min_eq_right t] at test
    exact decompose pr p.1 y (supply_bound p.1) (supply_bound y)
      (fun j ↦ ⟨(usage_le j).trans (bound j),(usage_le j).trans (bound j)⟩) test pay
  have cap : Flow.cost Y ≤ Flow.cost X := by
    unfold Flow.cost
    rw [p.sum_sizes,y.sum_sizes,← ncard_univ]
    exact ncard_le_ncard (subset_univ _)
  exact h.2 (le_antisymm h.1 cap)

/-- An a priori upper bound alone suffices for the radius. -/
theorem efficient_iff_width [Finite I] (pr : Private P g) (p : Partitioned X)
    (r : Substitutes u P C q) (sep : ∀ i, Disjoint (P i) C)
    (strict : ∀ i, StrictMono (u i)) (bound : ∀ j, load g q j ≤ d) :
    Efficient u X ↔ Tests u P C q g X (width d) := by
  refine ⟨fun po _ _ _ _ f c w ↦ necessary r sep strict p po f c w,?_⟩
  intro test
  apply (efficient_iff pr p r sep strict bound).mpr
  exact fun S h ↦ test S (h.trans (min_le_right _ _))

end FairMany.Pool
