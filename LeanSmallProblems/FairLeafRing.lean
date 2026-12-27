module

public import LeanSmallProblems.FairLeafCuts

/-! Coordinated strict claims from a family of nested or disjoint stocks. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


def Wants (u : I → Set G → R) (X : I → Set G) (k : ℕ) (i : I) :=
  {q | ∃ A, Scale.Claim u X k q i A}

def Batch (u : I → Set G → R) (X : I → Set G) (k : ℕ) (i : I)
    (T : Set I) (P : I → Set G) :=
  T.Nonempty ∧ Internal P T ∧ ∀ j ∈ T, Scale.Claim u X k j i (P j)

lemma Batch.none (b : Batch u X k i T P) (hu : ∀ i, StrictMono (u i)) : i ∉ T :=
  fun g ↦ (b.2.2 _ g).ne hu rfl

lemma Batch.sub (b : Batch u X k i T P) : Items P T ⊆ X i := by
  rintro _ ⟨j,t,h⟩
  exact (b.2.2 j t).sub h

variable [Finite I]

/-- When every person's stock supplies a demand for some person,
one can close the exchanges. Equal stocks use identical choices. -/
theorem demands_cycle (e : S.Nonempty)
    (g : ∀ j ∈ S, ∀ l ∈ S, P j = P l ∨ Disjoint (P j) (P l))
    (v : ∀ A ∈ P '' S, ∃ q ∈ S, ∃ B ⊆ A, Scale.Claim u X k q i B) :
    ∃ T ⊆ S, ∃ Q, Batch u X k i T Q ∧ ∀ j ∈ T, ∃ l ∈ T, Q j ⊆ P l := by
  classical
  have : Nonempty I := ⟨i⟩
  choose! f fS B sub c using v
  let h j := f (P j)
  have m (j) (s : j ∈ S) : P j ∈ P '' S := ⟨j,s,rfl⟩
  obtain ⟨T,t,d,o⟩ := ring_of_step (f := h) e (fun j s ↦ fS _ (m j s))
  choose! l b z using o
  let Q j := B (P (l j))
  refine ⟨T,t,Q,⟨d,?_,fun j s ↦ ?_⟩,fun j s ↦
    ⟨l j,b j s,sub _ (m _ (t (b _ s)))⟩⟩
  · intro j r x p q y u'
    rcases g _ (t (b j p)) _ (t (b r q)) with a|a
    · exact (z j p).symm.trans ((congrArg f a).trans (z r q))
    exact (disjoint_left.mp a (sub _ (m _ (t (b j p))) y)
      (sub _ (m _ (t (b r q))) u')).elim
  have eq : f (P (l j)) = j := z j s
  have d' := c _ (m _ (t (b j s)))
  rw [eq] at d'
  exact d'

end FairMany.Retain
