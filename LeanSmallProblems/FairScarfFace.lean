module

public import LeanSmallProblems.FairScarfCell

/-! In the absence of a colourful cell, every cell has zero or two
faces missing a given colour. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T V : Type*} {p : I → V → ℕ} {c : V → I}
  {i j r : I} {a b z : V} {X Y D : Set V}

def Faces (p : I → V → ℕ) (c : V → I) (i : I) (X : Set V) :=
  {Y | Face p c i Y ∧ Y ⊆ X}

def Cells (p : I → V → ℕ) (Y : Set V) :=
  {X | Cell p X ∧ Y ⊆ X}

variable [Finite I] [Finite V]

lemma Face.inj (f : Face p c i Y) : InjOn c Y := by
  have a := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at a
  have b := f.2.1
  exact injOn_of_ncard_image_eq (by rw [f.2.2]; omega) (by toFinite_tac)

omit [Finite I] [Finite V] in
lemma switch_image (e : z ∈ X) (v : b ≠ z) (h : c b = c z) :
    c '' (X \ {b}) = c '' X := by
  refine Subset.antisymm (image_mono sdiff_subset) ?_
  rintro _ ⟨l,t,rfl⟩
  by_cases d : l = b
  · exact ⟨z,⟨e,v.symm⟩,by rw [d,h]⟩
  exact ⟨l,⟨t,d⟩,rfl⟩

lemma Cell.two (x : Cell p X) (n : c '' X ≠ univ) (y : Y ∈ Faces p c i X) :
    (Faces p c i X).ncard = 2 := by
  have q : Face p c i Y := y.1
  have s : Y ⊆ X := y.2
  have a := q.2.1
  have t := x.2
  obtain ⟨z,f,g⟩ := enlarge s (by omega)
  have e : z ∈ X := g.symm ▸ mem_insert _ _
  have h : c z ≠ i := by
    intro h
    apply n
    rw [g,image_insert_eq,h,q.2.2]
    ext; simp; tauto
  obtain ⟨b,d,l⟩ := show c z ∈ c '' Y by rw [q.2.2]; exact h
  have v : b ≠ z := fun r ↦ f (r ▸ d)
  have same : c '' X = {i}ᶜ := by
    rw [g,image_insert_eq,insert_eq_of_mem (show c z ∈ c '' Y from ⟨b,d,l⟩),q.2.2]
  have j : X \ {b} ∈ Faces p c i X := by
    have w := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr (s d))
    rw [ncard_singleton] at w
    exact ⟨⟨x.1.sub sdiff_subset,by omega,(switch_image e v l).trans same⟩,sdiff_subset⟩
  have ne : Y ≠ X \ {b} := fun l ↦ (show b ∈ X \ {b} by rwa [← l]).2 rfl
  have all : Faces p c i X = {Y,X \ {b}} := by
    refine Subset.antisymm ?_ (insert_subset y (singleton_subset_iff.mpr j))
    rintro R ⟨p',s'⟩
    by_cases b' : z ∈ R
    · have o : b ∉ R := fun r ↦ v (p'.inj r b' l)
      refine Or.inr (mem_singleton_iff.mpr (eq_of_subset_of_ncard_le
        (show R ⊆ X \ {b} from fun i h ↦ ⟨s' h,fun g ↦ o ((show i = b from g) ▸ h)⟩) ?_))
      have := p'.2.1
      have := j.1.2.1
      omega
    refine Or.inl (eq_of_subset_of_ncard_le ?_ (by have := p'.2.1; omega))
    intro l r
    have := s' r
    rw [g] at this
    rcases this with rfl|h
    · exact (b' r).elim
    exact h
  rw [all,ncard_pair ne]

theorem faces_even (c : V → I) (i : I) (x : Cell p X) (n : c '' X ≠ univ) :
    (Faces p c i X).ncard = 0 ∨ (Faces p c i X).ncard = 2 := by
  rcases (Faces p c i X).eq_empty_or_nonempty with h|⟨Y,t⟩
  · exact Or.inl (by rw [h,ncard_empty])
  exact Or.inr (x.two n t)

end FairMany.Scarf
