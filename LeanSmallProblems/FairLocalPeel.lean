module

public import LeanSmallProblems.FairLocalTest

/-! Equivalent order-free form of the PO-local test. -/
@[expose] public section
namespace FairMany.Local
open Set

theorem peel_iff {α : Type*} [Finite α] (P : α → Set α → Prop)
    (down : ∀ x S T, T ⊆ S → P x S → P x T) (D : Set α) :
    (∀ S ⊆ D, S.Nonempty → ∃ x ∈ S, P x S) ↔
    ∃ w : α → ℕ, ∀ x ∈ D, P x {y ∈ D | w x ≤ w y} := by
  classical
  constructor
  · intro good
    suffices ∀ U ⊆ D, ∃ w : α → ℕ, ∀ x ∈ U, P x {y ∈ U | w x ≤ w y} from
      this D Subset.rfl
    intro U
    induction U using (measure (fun V : Set α ↦ V.ncard)).wf.induction with
    | h U ih =>
      intro sub
      by_cases ne : U.Nonempty
      · obtain ⟨a,b,p⟩ := good U sub ne
        have less : (U \ {a}).ncard < U.ncard :=
          ncard_lt_ncard ⟨sdiff_subset,fun z ↦ (z b).2 rfl⟩
        obtain ⟨w,e⟩ := ih (U \ {a}) less (sdiff_subset.trans sub)
        refine ⟨fun y ↦ if y = a then 0 else w y + 1,fun x t ↦ ?_⟩
        by_cases f : x = a
        · subst x; exact down a _ _ (fun _ z ↦ z.1) p
        apply down x _ _ _ (e x ⟨t,f⟩)
        rintro y ⟨v,g⟩
        by_cases l : y = a
        · simp [l,f] at g
        exact ⟨⟨v,l⟩,by simpa [l,f] using g⟩
      exact ⟨fun _ ↦ 0,fun x b ↦ False.elim (ne ⟨x,b⟩)⟩
  rintro ⟨w,p⟩ S sub ne
  obtain ⟨x,b,e⟩ := Set.Finite.exists_minimalFor w S (toFinite _) ne
  exact ⟨x,b,down x {y ∈ D | w x ≤ w y} S
    (fun _ a ↦ ⟨sub a,le_of_not_gt fun g ↦ g.not_ge (e a g.le)⟩)
    (p x (sub b))⟩

variable {I G R : Type*} [LinearOrder R] [Finite G]
  {u : I → Set G → R} {k d : ℕ}

def check (u : I → Set G → R) (k d : ℕ) (X : Set G) (S : Set (Set G)) :=
  ∀ i B, 0 < X.ncard → k < B.ncard → locked u i X B →
    (∀ A, A ⊂ B → u i A < u i X) →
    test k d {A ∈ S | u i A < u i X ∧ A ⊆ B}

def peelable (u : I → Set G → R) (k d : ℕ) :=
  ∀ S ⊆ {A : Set G | A.ncard ≤ d}, S.Nonempty → ∃ X ∈ S, check u k d X S

theorem rank_iff :
    peelable u k d ↔ ∃ w : Set G → ℕ, ∀ i X B, 0 < X.ncard → X.ncard ≤ d →
      k < B.ncard → locked u i X B → (∀ A, A ⊂ B → u i A < u i X) →
      test k d (inside (reversed (u i) w d X) B) := by
  have down : ∀ X S T, T ⊆ S → check u k d X S → check u k d X T :=
    fun _ _ _ sub p i B a b c l ↦ (p i B a b c l).down fun _ t ↦ ⟨sub t.1,t.2⟩
  unfold peelable
  rw [peel_iff _ down]
  constructor
  · rintro ⟨w,p⟩
    refine ⟨w,fun i X B a b c l v ↦ (p X b i B a c l v).down ?_⟩
    exact fun A t ↦ ⟨⟨t.1.1,t.1.2.2⟩,t.1.2.1,t.2⟩
  rintro ⟨w,p⟩
  refine ⟨w,fun X b i B a c l v ↦ (p i X B a b c l v).down ?_⟩
  exact fun A t ↦ ⟨⟨t.1.1,t.2.1,t.1.2⟩,t.2.2⟩

theorem of_peelable [Finite I] [Nonempty I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + k + d) (hd : 3 ≤ d) (p : peelable u k d) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨w,e⟩ := rank_iff.mp p
  exact at_point hu hk m hd w e

end FairMany.Local
