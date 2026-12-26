module

public import LeanSmallProblems.FairCeilingGroup
public import LeanSmallProblems.FairTwoExtra

/-! Counting personal benchmarks, excess stock and singleton matches. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {D : Set I} {i j : I} {k h : ℕ} {P : Set G}

lemma add_stock {A : Set G} (x : Feasible X) (a : A ⊆ Free X) (i : I) :
    ∃ W, Feasible W ∧ W i = X i ∪ A ∧ ∀ l, l ≠ i → W l = X l := by
  classical
  let W l := if l = i then X i ∪ A else X l
  refine ⟨W,?_,by simp [W],fun l n ↦ by simp [W,n]⟩
  intro l r z v w
  have d (j) (s : z ∈ A) (t : z ∈ X j) := a s j t
  unfold W at v w
  split_ifs at v w
  · exact ‹l = i›.trans ‹r = i›.symm
  · rcases v with v | v
    · exact ‹l = i›.trans (x v w)
    exact False.elim (d r v w)
  · rcases w with w | w
    · exact (x v w).trans ‹r = i›.symm
    exact False.elim (d l w v)
  exact x v w

variable [Finite G]

lemma give (x : Feasible X) (z : (X i).Nonempty) (c : k ≤ (Free X).ncard) :
    ∃ W, Feasible W ∧ k + 1 ≤ (W i).ncard ∧ ∀ l, l ≠ i → W l = X l := by
  obtain ⟨A,a,v⟩ := exists_subset_card_eq c
  obtain ⟨W,w,r,s⟩ := add_stock x a i
  have d : Disjoint (X i) A := disjoint_left.mpr fun _ g y ↦ a y i g
  have q := (ncard_pos (by toFinite_tac)).mpr z
  exact ⟨W,w,by rw [r,ncard_union_eq d]; omega,s⟩

lemma worst (u : I → Set G → R) (i : I) (m : h ≤ Nat.card G) :
    ∃ A : Set G, A.ncard = h ∧ ∀ B : Set G, B.ncard = h → u i A ≤ u i B := by
  obtain ⟨B,_,z⟩ := exists_subset_card_eq (show h ≤ (univ : Set G).ncard by rwa [ncard_univ])
  obtain ⟨A,a,d⟩ := Set.Finite.exists_minimalFor (u i)
    {A | A.ncard = h} (by toFinite_tac) ⟨B,z⟩
  exact ⟨A,a,fun _ e ↦ le_of_not_gt fun b ↦ b.not_ge (d e b.le)⟩

variable [Finite I]

lemma pool_hit {f : I → G} (inj : Injective f) (r : Pᶜ ⊆ range f)
    (s : ∀ z ∈ P, ∀ l, f l ∉ P → u l {z} < u l {f l})
    (x : Feasible X) (m : ∀ l, l ∉ D → u l {f l} ≤ u l (X l))
    (n : ∀ l ∉ D, (X l).ncard = 1) (g : j ∈ D) (h : D.ncard < (X j).ncard) :
    (X j ∩ P).Nonempty := by
  classical
  by_contra y
  let T := (f ⁻¹' Pᶜ) \ D
  have pick (l : T) : ∃ z ∈ Pᶜ, X l.val = {z} := by
    obtain ⟨z,a⟩ := ncard_eq_one.mp (n l l.property.2)
    have e := m l l.property.2
    rw [a] at e
    exact ⟨z,fun b ↦ (s z b _ l.property.1).not_ge e,a⟩
  choose v hv he using pick
  have hold (l) : v l ∈ X l.val := by simp [he]
  have b : Injective v := fun _ _ e ↦ Subtype.ext (x (hold _) (e.symm ▸ hold _))
  have dis : Disjoint (X j) (range v) := by
    rw [disjoint_left]
    rintro _ t ⟨l,rfl⟩
    exact l.property.2 (x t (hold l) ▸ g)
  have sub : X j ∪ range v ⊆ Pᶜ := by
    rintro z (q | ⟨l,rfl⟩)
    · exact fun e ↦ y ⟨z,q,e⟩
    exact hv l
  have a := ncard_le_ncard sub
  rw [ncard_union_eq dis,ncard_range_of_injective b,Nat.card_coe_set_eq] at a
  have t : Pᶜ.ncard ≤ T.ncard + D.ncard := by
    rw [← ncard_preimage_of_injective_subset_range inj r]
    exact ncard_le_ncard_sdiff_add_ncard _ _
  omega

lemma pair_large (x : Feasible X) (n : ∀ l, (X l).Nonempty) (e : i ≠ j)
    (a : h < (X i).ncard) (b : k < (X j).ncard)
    (m : Nat.card G ≤ Nat.card I + h + k) :
    (X i).ncard = h + 1 ∧ (X j).ncard = k + 1 ∧
      ∀ l ∉ ({i,j} : Set I), (X l).ncard = 1 := by
  choose r w using n
  have inj : Injective r := fun _ _ d ↦ x (w _) (d.symm ▸ w _)
  let T := ({i,j} : Set I)ᶜ
  have ct : T.ncard + 2 = Nat.card I := by
    have c := ncard_add_ncard_compl ({i,j} : Set I)
    rw [ncard_pair e] at c
    exact (Nat.add_comm _ _).trans c
  have p : Disjoint (X i) (X j) := disjoint_left.mpr fun _ v w ↦ e (x v w)
  have off (l) (d : l ∈ T) : X l ⊆ (X i ∪ X j)ᶜ :=
    fun _ v q ↦ q.elim (fun s ↦ d (Or.inl (x v s))) (fun s ↦ d (Or.inr (x v s)))
  have sub : r '' T ⊆ (X i ∪ X j)ᶜ := image_subset_iff.mpr fun l d ↦ off l d (w _)
  have c := ncard_le_ncard sub
  have z := ncard_add_ncard_compl (X i ∪ X j)
  rw [ncard_union_eq p] at z
  rw [ncard_image_of_injective _ inj] at c
  have eq := eq_of_subset_of_ncard_le sub (by rw [ncard_image_of_injective _ inj]; omega)
  refine ⟨by omega,by omega,fun l d ↦ ncard_eq_one.mpr ⟨r l,?_⟩⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (w l))
  intro y v
  have t := off l d v
  rw [← eq] at t
  obtain ⟨q,_,rfl⟩ := t
  rw [x (w q) v]
  rfl

end FairMany.Ceiling
