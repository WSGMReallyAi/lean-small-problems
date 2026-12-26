module

public import LeanSmallProblems.FairFrontierRows

/-! Maximize a projection of the utility vector while keeping personal
floors for all agents. Different projections can use exactly the same
floors, including projections specified by an arbitrary index family. -/
@[expose] public section
namespace FairMany.Front
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {E : Policy I G}
  {K r : I → ℕ} {F H X Y W : I → Set G} {b k : ℕ} {i : I} {S : Set I}

/-- PO on S subject only to the floor vector, and global PO everywhere. -/
structure Panel (u : I → Set G → R) (F : I → Set G) (S : Set I) (Y : I → Set G) : Prop where
  part : Partitioned Y
  po : Efficient u Y
  base : Meets u F Y
  top : ∀ W, Feasible W → Meets u F W → (∀ i ∈ S, u i (Y i) ≤ u i (W i)) →
    ∀ i ∈ S, u i (W i) ≤ u i (Y i)

variable [Finite I] [Finite G]

theorem panel [Nonempty I] (hu : ∀ i, StrictMono (u i)) (a : attainable u F)
    (S : Set I) : ∃ Y, Panel u F S Y := by
  obtain ⟨A,g⟩ := a
  let vec (W : I → Set G) (i : S) := u i (W i)
  obtain ⟨X,⟨x,m⟩,p⟩ := Set.Finite.exists_maximalFor vec
    {W | Feasible W ∧ Meets u F W} (by toFinite_tac) ⟨A,g⟩
  obtain ⟨Y,y,c,po,h⟩ := extend hu x
  refine ⟨Y,⟨y,c⟩,po,fun i ↦ (m i).trans (h i),?_⟩
  intro W w v z i e
  exact le_trans (p (j := W) ⟨w,v⟩ (fun j ↦ (h j).trans (z j j.property)) ⟨i,e⟩) (h i)

theorem Panel.all_used (p : Panel u F S Y) (hu : ∀ i, StrictMono (u i))
    (s : S.Nonempty) (w : Feasible W) (g : Meets u F W)
    (v : ∀ i ∈ S, u i (Y i) ≤ u i (W i)) : Free W = ∅ := by
  obtain ⟨i,a⟩ := s
  by_contra e
  obtain ⟨X,x,t,b,_⟩ := boost w hu {i} (by
    rw [ncard_singleton]
    exact (ncard_pos (by toFinite_tac)).mpr (ne_empty_iff_nonempty.mp e))
  exact ((v i a).trans_lt (b i rfl)).not_ge (p.top X x (fun j ↦ (g j).trans (t j))
    (fun j m ↦ (v j m).trans (t j)) i a)

theorem Panel.outside (p : Panel u F S Y) (hu : ∀ i, StrictMono (u i))
    (s : S.Nonempty) (e : i ∉ S) {A : Set G} (a : A ⊂ Y i) :
    u i A < u i (F i) := by
  apply lt_of_not_ge
  intro g
  obtain ⟨W,⟨w,c,v⟩,y⟩ := reflow_trim (u := u) (b := 1) p.part.1 a.1 (ncard_lt_ncard a)
  have m : Meets u F W := by
    intro l
    by_cases h : l = i
    · rwa [h,y]
    exact (p.base l).trans (v l h)
  rw [p.all_used hu s w m (fun j z ↦ v j fun h ↦ e (h ▸ z)), ncard_empty] at c
  omega

theorem Panel.individual (p : Panel u F S Y) (hu : ∀ i, StrictMono (u i))
    (s : S.Nonempty) (h : RecoverAt u K r F) (pos : ∀ i, 0 < r i) :
    failures u K Y ⊆ S := by
  intro i bad
  by_contra e
  obtain ⟨W,⟨w,c,v⟩,g⟩ := h Y p.part p.po p.base i bad
  have m : Meets u F W := by
    intro l
    by_cases z : l = i
    · rwa [z]
    exact (p.base l).trans (v l z)
  rw [p.all_used hu s w m (fun j z ↦ v j fun a ↦ e (a ▸ z)),ncard_empty] at c
  exact (pos i).not_ge c

theorem Panel.collective (p : Panel u F S Y) (hu : ∀ i, StrictMono (u i))
    (s : S.Nonempty) (h : OpenAt u E b F) (pos : 0 < b) (e : (E Y).Nonempty) :
    (S ∩ E Y).Nonempty := by
  obtain ⟨W,w⟩ := h Y p.part p.po p.base e
  by_contra! z
  have o : ∀ i ∈ S, u i (Y i) ≤ u i (W i) :=
    fun i v ↦ w.keep i fun a ↦ (show i ∉ S ∩ E Y by rw [z]; simp) ⟨v,a⟩
  have t := w.spare
  rw [p.all_used hu s w.feasible w.paid o,ncard_empty] at t
  exact pos.not_ge t

theorem Panel.unique (p : Panel u F {i} Y) (hu : ∀ i, StrictMono (u i))
    (h : RecoverAt u K r F) (pos : ∀ i, 0 < r i)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    failures u K Y = {i} := by
  have n : (failures u K Y).Nonempty :=
    not_forall.mp (show ¬ BudgetEF K u Y from fun e ↦ no ⟨Y,p.part,p.po,e⟩)
  have sub := p.individual hu (singleton_nonempty i) h pos
  obtain ⟨j,e⟩ := n
  exact sub.antisymm (singleton_subset_iff.mpr (mem_singleton_iff.mp (sub e) ▸ e))

/-- For every panel, some binding obstruction has to occur inside it.
All other agents there have bundles that are inclusion-minimal at their
floor. In the singleton case the failing target is unique. -/
theorem family [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (pos : ∀ i, 0 < r i) (cap : ∀ i, r i ≤ K i + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ F, RecoverAt u K r F ∧ (∀ i, ∃ Y, OwnerRow u (K i) F i (r i) Y) ∧
      (∀ S : Set I, ∃ Y, Panel u F S Y) ∧
      ∀ S : Set I, S.Nonempty → ∀ Y, Panel u F S Y →
        (failures u K Y).Nonempty ∧ failures u K Y ⊆ S ∧
        (∀ i ∉ S, ∀ A ⊂ Y i, u i A < u i (F i)) := by
  obtain ⟨F,h,z⟩ := reflow_at hu pos cap no
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨X,x⟩ := z i
  refine ⟨F,h,z,panel hu ⟨X,x.part.1,x.base⟩,?_⟩
  intro S s Y p
  exact ⟨not_forall.mp (show ¬ BudgetEF K u Y from fun a ↦ no ⟨Y,p.part,p.po,a⟩),
    p.individual hu s h pos,fun _ d _ ↦ p.outside hu s d⟩

end FairMany.Front
