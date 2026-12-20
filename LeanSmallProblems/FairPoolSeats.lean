module

public import LeanSmallProblems.FairPoolSingle

/-! Labelling a supply by bounded destination slots. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] [Finite I] {T : Set G} {R : Set I} {m : ℕ}

lemma seats (room : T.ncard ≤ R.ncard * m) :
    ∃ F : I → Set G, Feasible F ∧ (∀ i, F i ⊆ T) ∧ (∀ x ∈ T, ∃ i, x ∈ F i) ∧
    (∀ i, (F i).ncard ≤ m) ∧ (∀ i, i ∉ R → F i = ∅) ∧
    (T.ncard = R.ncard * m → ∀ i ∈ R, (F i).ncard = m) := by
  classical
  let := Fintype.ofFinite T
  let := Fintype.ofFinite R
  have card : Fintype.card T ≤ Fintype.card (R × Fin m) := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq]
      using room
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le card
  let F (g : I) := {x | ∃ h : x ∈ T, (e ⟨x,h⟩).1.val = g}
  refine ⟨F,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
  · rintro _ _ ⟨h,_⟩; exact h
  · exact fun x t ↦ ⟨_,t,rfl⟩
  · intro i
    have inc (x : F i) : x.val ∈ T := x.property.choose
    let f (x : F i) := (e ⟨x.val,inc x⟩).2
    have inj : Injective f := by
      intro x y h
      have a : (e ⟨x.val,inc x⟩).1.val = i := x.property.choose_spec
      have b : (e ⟨y.val,inc y⟩).1.val = i := y.property.choose_spec
      exact Subtype.ext (congrArg (fun z : T ↦ z.val) (e.injective
        (Prod.ext (Subtype.ext (a.trans b.symm)) h)))
    have := Nat.card_le_card_of_injective f inj
    rwa [Nat.card_coe_set_eq,Nat.card_fin] at this
  · intro i n
    apply eq_empty_of_forall_notMem
    rintro x ⟨h,rfl⟩
    exact n (e ⟨x,h⟩).1.property
  intro eq i hi
  have same : Fintype.card T = Fintype.card (R × Fin m) := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq]
      using eq
  let u := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective,same⟩)
  let f (j : Fin m) := (u.symm (⟨i,hi⟩,j)).val
  have h : range f = F i := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨(u.symm _).property,?_⟩
      change (u (u.symm (⟨i,hi⟩,j))).1.val = i
      rw [u.apply_symm_apply]
    rintro ⟨t,w⟩
    have r : (u ⟨x,t⟩).1 = ⟨i,hi⟩ := Subtype.ext w
    refine ⟨(u ⟨x,t⟩).2,?_⟩
    unfold f
    rw [← r,Prod.mk.eta,u.symm_apply_apply]
  have inj : Injective f := fun _ _ t ↦ congrArg Prod.snd (u.symm.injective (Subtype.ext t))
  rw [← h,ncard_range_of_injective inj,Nat.card_fin]

omit [Finite G] [Finite I] in
lemma join_seats {A B : I → Set G} {S : Set G}
    (a : Feasible A) (b : Feasible B) (u : ∀ i, A i ⊆ S) (v : ∀ i, Disjoint (B i) S) :
    Feasible (fun i ↦ A i ∪ B i) := by
  intro i j x l r
  rcases l with h|h <;> rcases r with t|t
  · exact a h t
  · exact False.elim (disjoint_left.mp (v j) t (u i h))
  · exact False.elim (disjoint_left.mp (v i) h (u j t))
  exact b h t

end FairMany.PairBlock
