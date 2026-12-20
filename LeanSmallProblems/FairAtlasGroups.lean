module

public import LeanSmallProblems.FairAtlasHall

/-! The observer witnessing a failed common deletion may depend on the
deletion, and the same observer may witness several failures. -/
@[expose] public section
namespace FairMany.Atlas
open Set Access
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] [Fintype T] {S : Set I} {O : T → Set I} {v : T → I → R}
  {A : T → Set G} {c : T → ℕ}

def raised (S : Set I) (O : T → Set I) (u : I → Set G → R) (v : T → I → R) :=
  ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = S ∧
    ∀ t, ∃ i ∈ O t, v t i < u i (Y i)

/-- Keep one highest threshold among all tests assigned to each observer. -/
theorem coalesce (m : ∀ i, StrictMono (u i)) (s : S.Nonempty) (sub : ∀ t, O t ⊆ S)
    (cap : (∑ t, c t) + S.ncard ≤ Nat.card G)
    {B : T → Set G} (b : Feasible B) (e : ∀ t, (B t).ncard = c t + 1)
    (gain : ∀ t, ∃ i ∈ O t, v t i < u i (B t)) : raised S O u v := by
  classical
  choose a mem win using gain
  let J := range a
  let := Fintype.ofFinite J
  have pick (i : J) : ∃ t, a t = i.val ∧ ∀ r, a r = i.val → v r i ≤ v t i := by
    obtain ⟨r,q⟩ := i.property
    obtain ⟨t,h,l⟩ := Set.Finite.exists_maximalFor (fun r ↦ v r i)
      {r | a r = i.val} (toFinite _) ⟨r,q⟩
    exact ⟨t,h,fun z w ↦ le_of_not_gt fun p ↦ p.not_ge (l (j := z) w p.le)⟩
  choose f right best using pick
  have inj : Function.Injective f := fun i j h ↦ Subtype.ext
    ((right i).symm.trans ((congrArg a h).trans (right j)))
  let D (i : I) := if h : i ∈ J then B (f ⟨i,h⟩) else ∅
  have eq (i : J) : D i = B (f i) := by simp [D,i.property]
  have d : Feasible D := by
    intro i j x p q
    unfold D at p q
    split at p <;> split at q
    · exact congrArg Subtype.val (inj (b p q))
    all_goals simp_all only [notMem_empty]
  have l : live D = J := by
    ext i
    change (D i).Nonempty ↔ i ∈ J
    by_cases h : i ∈ J
    · rw [← ncard_pos (toFinite _),show D i = B (f ⟨i,h⟩) from eq ⟨i,h⟩,e]
      simp [h]
    simp [D,h]
  have js : J ⊆ S := by rintro _ ⟨t,rfl⟩; exact sub t (mem t)
  have le : (∑ i : J, c (f i)) ≤ ∑ t, c t := by
    rw [← Finset.sum_image inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
  have room : used D + (S \ J).ncard ≤ Nat.card G := by
    have un : (⋃ i, D i) = ⋃ i : J, B (f i) := by
      apply Subset.antisymm
      · refine iUnion_subset fun i ↦ ?_
        by_cases t : i ∈ J
        · rw [show D i = B (f ⟨i,t⟩) from eq ⟨i,t⟩]
          exact subset_iUnion (fun j ↦ B (f j)) (⟨i,t⟩ : J)
        simp [D,t]
      exact iUnion_subset fun i ↦ (eq i) ▸ subset_iUnion D i.val
    have y : Feasible (fun i ↦ B (f i)) := fun _ _ _ r t ↦ inj (b r t)
    rw [used,un,← y.sum_sizes]
    simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,mul_one,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    have := ncard_sdiff_add_ncard_of_subset js
    omega
  obtain ⟨Y,y,z,w,r⟩ := (project m s js (fun i ↦ u i (D i))).mpr ⟨D,d,l,room,fun _ _ ↦ le_rfl⟩
  refine ⟨Y,y,z,w,fun t ↦ ⟨a t,mem t,?_⟩⟩
  let i : J := ⟨a t,⟨t,rfl⟩⟩
  have k := win (f i)
  rw [right i,← eq] at k
  exact (best i t rfl).trans_lt (k.trans_le (r i i.property))

theorem group_hall (m : ∀ i, StrictMono (u i)) (s : S.Nonempty) (sub : ∀ t, O t ⊆ S)
    (cap : (∑ t, c t) + S.ncard ≤ Nat.card G)
    (h : Hall A (fun t ↦ c t + 1))
    (fail : ∀ t, ∀ B ⊆ A t, B.ncard = c t + 1 → ∃ i ∈ O t, v t i < u i B) :
    raised S O u v := by
  obtain ⟨B,b,a,e⟩ := hall_iff.mp h
  exact coalesce m s sub cap b e (fun t ↦ fail t _ (a t) (e t))

end FairMany.Atlas
