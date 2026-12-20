module

public import LeanSmallProblems.FairAtlasPeak

/-! Compatibility of additional strict comparisons on a fixed ranked frontier. -/
@[expose] public section
namespace FairMany.Atlas
open Set

variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E F : Requests I G}
  {X : Plan I G} {i : I} {A : Set G}

def add (E F : Requests I G) : Requests I G := fun X i A ↦ E X i A ∨ F X i A

def pick (S : Set I) (o : I → Plan I G) (D : Plan I G) : Requests I G :=
  fun X i A ↦ i ∈ S ∧ X = o i ∧ A = D i

lemma Complete.weaken (h : Complete P w E)
    (sub : ∀ X ∈ P, ∀ i A, F X i A → E X i A) : Complete P w F := by
  refine ⟨h.full,h.maximal,h.ties,fun S o D f t ↦ h.packs S o D f ?_⟩
  intro i a
  obtain ⟨b,c⟩ := t i a
  exact ⟨b,Or.imp_left (sub _ b _ _) c⟩

/-- Retain only new comparisons used by this particular packing. -/
theorem local_iff (h : Complete P w E) :
    Complete P w (add E F) ↔
    ∀ (S : Set I) (o : I → Plan I G) (D : Plan I G), Feasible D →
      (∀ i ∈ S, o i ∈ P ∧ F (o i) i (D i)) → Complete P w (add E (pick S o D)) := by
  constructor
  · intro a S o D _ t
    apply a.weaken
    rintro _ _ i _ (b|⟨s,rfl,rfl⟩)
    · exact .inl b
    exact .inr (t i s).2
  intro test
  refine ⟨h.full,h.maximal,h.ties,fun S o D f t ↦ ?_⟩
  let J := {i | i ∈ S ∧ F (o i) i (D i)}
  have c := test J o D f (fun i s ↦ ⟨(t i s.1).1,s.2⟩)
  apply c.packs S o D f
  intro i a
  obtain ⟨b,r⟩ := t i a
  exact ⟨b,Or.imp_left (Or.imp_right fun d ↦ ⟨⟨a,d⟩,rfl,rfl⟩) r⟩

variable [Finite I] [Finite G] [Nonempty I]

lemma Complete.nonempty (h : Complete P w E) (x : X ∈ P) (a : E X i A) : A.Nonempty := by
  obtain ⟨v,m,e,_⟩ := complete_iff.mp h
  by_contra! n
  exact (e X x i A a).not_ge ((m.strict i).monotone (by simp [n]))

omit [Nonempty I] in
/-- A failure has a witness with at most min(n,m) distinct agents, provided
the requested bundles are nonempty. -/
theorem bounded_iff (h : Complete P w E) (pos : ∀ X ∈ P, ∀ i A, F X i A → A.Nonempty) :
    Complete P w (add E F) ↔
    ∀ (S : Set I) (o : I → Plan I G) (D : Plan I G), Feasible D →
      S.ncard ≤ min (Nat.card I) (Nat.card G) →
      (∀ i ∈ S, o i ∈ P ∧ F (o i) i (D i)) → Complete P w (add E (pick S o D)) := by
  rw [local_iff h]
  refine ⟨fun a S o D d _ ↦ a S o D d,fun a S o D d t ↦ a S o D d ?_ t⟩
  have sub : S ⊆ live D := fun i b ↦ pos _ (t i b).1 _ _ (t i b).2
  have v := spent (J := ∅) d
  rw [sdiff_empty] at v
  exact le_min (ncard_le_card _) ((ncard_le_ncard sub).trans ((Nat.le_add_left _ _).trans v))

end FairMany.Atlas
