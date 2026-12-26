module

public import LeanSmallProblems.FairMarginCost

/-! Keep one owner's component in the first allocation. The edges
through the second large package do not have to be retained. All
other components are taken from the second allocation. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Swap

variable {I G : Type*} {X Y : I → Set G} {i j : I} {D : Set I} {C A : Set G}

structure Cut (X Y : I → Set G) (i j : I) (D : Set I) : Prop where
  inside : i ∈ D
  outside : j ∉ D
  sep : ∀ ⦃l⦄, l ∈ D → ∀ ⦃q⦄, q ∉ D → q ≠ j → Disjoint (X l) (Y q)
  weight : D.ncard ≤ ((Items X D \ Y i) \ Y j).ncard + 1

lemma Cut.glue (d : Cut X Y i j D) (x : Feasible X) (y : Feasible Y)
    (n : Disjoint A (Items X D)) (o : ∀ q, q ∉ D → q ≠ j → Disjoint A (Y q)) :
    ∃ W, Feasible W ∧ W i = X i ∧ W j = A ∧ ∀ l, l ≠ i → l ≠ j → W l = X l ∨ W l = Y l := by
  classical
  let W l := if l = j then A else if l ∈ D then X l else Y l
  have l (q) (e : q ∈ D) : W q = X q := by
    have t : q ≠ j := fun b ↦ d.outside (b ▸ e)
    simp [W,e,t]
  have r (q) (e : q ∉ D) (t : q ≠ j) : W q = Y q := by simp [W,e,t]
  have a : W j = A := by simp [W]
  have clear (q) (t : q ≠ j) : Disjoint (W j) (W q) := by
    rw [a]
    by_cases e : q ∈ D
    · rw [l q e]
      exact disjoint_left.mpr fun _ b v ↦ disjoint_left.mp n b ⟨q,e,v⟩
    rw [r q e t]
    exact o q e t
  refine ⟨W,?_,l i d.inside,a,fun q _ v ↦ ?_⟩
  · intro p q z h g
    by_cases u : p = j
    · subst p; exact by_contradiction fun t ↦ disjoint_left.mp (clear q (Ne.symm t)) h g
    by_cases t : q = j
    · subst q; exact False.elim (disjoint_left.mp (clear p u) g h)
    by_cases b : p ∈ D
    · rw [l _ b] at h
      by_cases c : q ∈ D
      · rw [l _ c] at g; exact x h g
      rw [r _ c t] at g
      exact False.elim (disjoint_left.mp (d.sep b c t) h g)
    rw [r _ b u] at h
    by_cases c : q ∈ D
    · rw [l _ c] at g; exact False.elim (disjoint_left.mp (d.sep c b u) g h)
    rw [r _ c t] at g
    exact y h g
  by_cases b : q ∈ D
  · exact .inl (l q b)
  exact .inr (r q b v)

variable [Finite I] [Finite G]

theorem cut (x : Feasible X) (y : Feasible Y) (e : i ≠ j) : ∃ D, Cut X Y i j D := by
  let O : Set I := {j}ᶜ
  obtain ⟨f,b⟩ := group x y O (Y i)ᶜ
  let D : Set I := {l ∈ O | f l = f i}
  have l : i ∈ D := ⟨e,rfl⟩
  have r : j ∉ D := fun a ↦ a.1 rfl
  refine ⟨D,l,r,?_,?_⟩
  · intro p h q s t
    apply disjoint_left.mpr
    intro z u v
    have out : z ∉ Y i := fun g ↦ s (y g v ▸ l)
    exact s ⟨t,(b.together out h.1 u t v).symm.trans h.2⟩
  have c := b.cost D (fun _ a ↦ a.1) (fun _ a _ d g ↦ ⟨d,g.trans a.2⟩)
  have v := ncard_le_ncard (show f '' D ⊆ {f i} by rintro _ ⟨p,d,rfl⟩; exact d.2)
  rw [ncard_singleton] at v
  have g := ncard_le_ncard (show edges X Y (Y i)ᶜ D ⊆ (Items X D \ Y i) \ Y j from
    fun _ a ↦ ⟨⟨a.2.1,a.1⟩,apart y r a.2.2⟩)
  omega

theorem Cut.size {δ : ℕ} (d : Cut X Y i j D) (x : Feasible X)
    (live : ∀ l, (X l).Nonempty) (s : D.ncard + δ ≤ (Items X D \ Y i).ncard + 1) :
    Nat.card I + (X j).ncard + (Y i ∩ Items X D).ncard + δ ≤ Nat.card G + 2 := by
  let O := Dᶜ \ {j}
  have a : Disjoint (Items X D) (Items X O) :=
    items_dis x (disjoint_left.mpr fun _ v w ↦ w.1 v)
  have b : Disjoint (X j) (Items X D ∪ Items X O) :=
    disjoint_union_right.mpr ⟨disjoint_left.mpr (fun _ g v ↦ apart x d.outside v g),
      disjoint_left.mpr (fun _ g v ↦ apart x (show j ∉ O from fun e ↦ e.2 rfl) v g)⟩
  have z := ncard_le_card (X j ∪ (Items X D ∪ Items X O))
  rw [ncard_union_eq b,ncard_union_eq a] at z
  have := items_bound (O := O) x (fun l _ ↦ live l)
  have t : O.ncard + 1 = Dᶜ.ncard := by
    have p := (ncard_pos (s := Dᶜ) (by toFinite_tac)).mpr ⟨j,d.outside⟩
    unfold O
    rw [ncard_sdiff_singleton_of_mem (show j ∈ Dᶜ from d.outside)]
    omega
  have := ncard_add_ncard_compl D
  have g := ncard_inter_add_ncard_sdiff_eq_ncard (Items X D) (Y i)
  rw [inter_comm] at g
  omega

end FairMany.Margin
