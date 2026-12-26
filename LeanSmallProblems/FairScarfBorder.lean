module

public import LeanSmallProblems.FairScarfPair
public import Mathlib.Basic.Finite.Sum

/-! One artificial vertex per coordinate, last at that coordinate
and ahead of every real vertex elsewhere. There is exactly one
all-artificial face for a specified missing colour. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T : Type*} {p : I → I ⊕ T → ℕ} {c : T → I}
  {i j r : I} {a b z : T} {X Y : Set (I ⊕ T)}

structure Frame (p : I → I ⊕ T → ℕ) : Prop where
  inj : ∀ i, Injective (p i)
  first : ∀ i j, i ≠ j → ∀ z, p i (.inl j) < p i (.inr z)
  last : ∀ i z, p i (.inr z) < p i (.inl i)

def border (T : Type*) (i : I) : Set (I ⊕ T) :=
  Sum.inl '' {i}ᶜ

def paint (c : T → I) : I ⊕ T → I := Sum.elim id c

lemma border_left : (Sum.inl j : I ⊕ T) ∈ border T i ↔ j ≠ i := by
  simp [border]

lemma border_right : (Sum.inr z : I ⊕ T) ∉ border T i := by
  simp [border]

lemma original (f : Face p (paint c) i Y) (h : Y ≠ border T i) :
    ∃ t, Sum.inr t ∈ Y := by
  by_contra! n
  apply h
  ext v
  cases v with
  | inr t => exact iff_of_false (n _) border_right
  | inl j =>
    rw [border_left]
    constructor
    · intro a
      have b := mem_image_of_mem (paint c) a
      rw [f.2.2] at b
      exact b
    intro a
    obtain ⟨x,b,d⟩ := show j ∈ paint c '' Y by rw [f.2.2]; exact a
    cases x with
    | inr t => exact (n t b).elim
    | inl l => exact (show l = j from d) ▸ b

lemma Frame.max [Nonempty T] (h : Frame p) (i) (x) : p i x ≤ p i (.inl i) := by
  cases x with
  | inr t => exact (h.last _ _).le
  | inl j =>
    by_cases d : i = j
    · rw [d]
    obtain ⟨z⟩ := (inferInstance : Nonempty T)
    exact ((h.first i j d z).trans (h.last i z)).le

lemma pure_impossible [Nonempty T] (h : Frame p) (d : Dominant p X)
    (a : ∀ i, Sum.inl i ∈ X) : False := by
  obtain ⟨z⟩ := (inferInstance : Nonempty T)
  obtain ⟨i,r⟩ := d (.inr z)
  exact (h.last _ z).not_ge (r _ (a i))

variable [Finite I] [Finite T]

omit [Finite T] in
lemma border_size : (border T i).ncard + 1 = Nat.card I := by
  have t := ncard_add_ncard_compl ({i} : Set I)
  rw [ncard_singleton] at t
  rw [border,ncard_image_of_injective _ Sum.inl_injective,add_comm]
  exact t

variable [Nonempty T]

omit [Finite T] in
theorem Frame.border_face (h : Frame p) (c : T → I) (i) :
    Face p (paint c) i (border T i) := by
  refine ⟨?_,border_size,?_⟩
  · rintro (j|z)
    · exact ⟨j,fun x _ ↦ h.max _ _⟩
    refine ⟨i,?_⟩
    rintro _ ⟨j,d,rfl⟩
    exact (h.first i j (Ne.symm d) z).le
  rw [border,image_image]
  exact image_id _

omit [Finite I] [Finite T] [Nonempty T] in
lemma Frame.cheapest (h : Frame p) (d : Dominant p (insert (.inr z) (border T i))) :
    ∀ t, p i (.inr z) ≤ p i (.inr t) := by
  intro t
  obtain ⟨j,b⟩ := d (.inr t)
  by_cases e : j = i
  · subst j; exact b _ (mem_insert _ _)
  exact ((h.last j t).not_ge (b _ (.inr (border_left.mpr e)))).elim

theorem Frame.border_count (h : Frame p) (i) : (Cells p (border T i)).ncard = 1 := by
  obtain ⟨z,_,l⟩ := Set.Finite.exists_minimalFor (fun t ↦ p i (.inr t))
    univ (by toFinite_tac) (univ_nonempty (α := T))
  have m (t) : p i (.inr z) ≤ p i (.inr t) :=
    le_of_not_gt fun d ↦ d.not_ge (l (mem_univ _) d.le)
  apply ncard_eq_one.mpr
  refine ⟨insert (.inr z) (border T i),Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)⟩
  · rintro X ⟨⟨x,a⟩,s⟩
    obtain ⟨v,n,rfl⟩ := enlarge s (border_size.trans a.symm)
    cases v with
    | inl j =>
      have b : j = i := by_contradiction fun e ↦ n (border_left.mpr e)
      subst j
      exact (pure_impossible h x (fun q ↦ by
        by_cases w : q = i
        · exact Or.inl (by rw [w])
        exact Or.inr (border_left.mpr w))).elim
    | inr t =>
      have o := h.inj i (le_antisymm (h.cheapest x z) (m t))
      rw [o]
      exact rfl
  refine ⟨⟨?_,by rw [ncard_insert_of_notMem border_right,border_size]⟩,subset_insert _ _⟩
  rintro (j|t)
  · exact ⟨j,fun x _ ↦ h.max _ _⟩
  refine ⟨i,?_⟩
  rintro _ (rfl|⟨j,d,rfl⟩)
  · exact m t
  exact (h.first _ _ (Ne.symm d) _).le

omit [Nonempty T] in
theorem Frame.interior (h : Frame p) (f : Face p (paint c) i Y) (d : Y ≠ border T i) :
    (Cells p Y).ncard = 2 := by
  obtain ⟨t,m⟩ := original f d
  apply pair f.1 f.2.1 h.inj ⟨_,m⟩
  intro v l j
  exact ⟨.inl j,fun r n ↦ (h.first _ _ n t).trans_le ((l r).2 _ m)⟩

end FairMany.Scarf
