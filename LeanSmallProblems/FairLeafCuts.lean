module

public import LeanSmallProblems.FairLeafStop

/-! Single-recipient releases are nested or disjoint in every directed transfer graph. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


/-- Stock held by the original forced set but released on omission of q.
Common free goods are deliberately excluded. -/
def Released (W X : I → Set G) (i q : I) := Gate W X i ∅ \ Gate W X i {q}

lemma path_miss (o : i ≠ q) (e : j ∉ Path W X i {q}) :
    Path W X i {q} ⊆ Path W X i {j} := by
  have v : Disjoint (Path W X i {q}) {j} := disjoint_singleton_right.mpr e
  have n : Disjoint (Path W X i {q}) {q} := path_cut o
  refine Subset.trans (force_in (D := Path W X i {q} ∩ Path W X i {j})
    (n.mono_left inter_subset_left) (fun _ d ↦ ⟨force_start d,force_start d⟩) ?_) inter_subset_right
  intro l t z p h
  have u : z ∈ Path W X i {q} := force_closed _ t.1 _ p h
  exact ⟨u,force_closed _ t.2 _ (fun c ↦ disjoint_left.mp v u c) h⟩

lemma released_le (v : Path W X i {q} ⊆ Path W X i {j}) :
    Released W X i j ⊆ Released W X i q := by
  rintro a ⟨h,c⟩
  exact ⟨h,fun g ↦ c ⟨g.1,by
    obtain ⟨l,t,z⟩ := g.2
    exact ⟨l,v t,z⟩⟩⟩

theorem nested_or_disjoint (o : i ≠ q) (v : i ≠ j) :
    Released W X i j ⊆ Released W X i q ∨ Released W X i q ⊆ Released W X i j ∨
      Disjoint (Released W X i j) (Released W X i q) := by
  by_cases e : j ∈ Path W X i {q}
  · by_cases d : q ∈ Path W X i {j}
    · right; right
      have c : Path W X i ∅ ⊆ Path W X i {q} ∪ Path W X i {j} := by
        apply force_in (disjoint_empty _) (fun _ x ↦ Or.inl (force_start x))
        rintro l (t|t) z _ h
        · by_cases g : z = q
          · exact Or.inr (g.symm ▸ d)
          exact Or.inl (force_closed _ t _ g h)
        by_cases g : z = j
        · exact Or.inl (g.symm ▸ e)
        exact Or.inr (force_closed _ t _ g h)
      rw [disjoint_left]
      rintro a ⟨⟨y,l,t,b⟩,n⟩ ⟨_,m⟩
      exact (c t).elim (fun b' ↦ m ⟨y,l,b',b⟩) (fun b' ↦ n ⟨y,l,b',b⟩)
    exact Or.inr (Or.inl (released_le (path_miss v d)))
  exact Or.inl (released_le (path_miss o e))

end FairMany.Retain
