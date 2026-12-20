module

public import LeanSmallProblems.FairSceneFrame

/-! Encode arbitrary rankings of the marked allocations, with a common floor. -/
@[expose] public section
namespace FairMany.Deletion
open Set

variable {I G T : Type} {X : T → I → Set G} {K : T → Masks I G}
  {p : T → Table I} {b : ℕ} {i j : I} {s t : T} {A B : Set G}

open Classical in
noncomputable def points (X : T → I → Set G) (K : T → Masks I G) (b : ℕ)
    (w : T → I → ℕ) (i : I) (A : Set G) : ℕ ×ₗ ℕ :=
  if h : ∃ t, X t i = A then toLex (1,w h.choose i)
  else if Ready X K b i A then toLex (2,A.ncard) else toLex (0,A.ncard)

variable [Nontrivial I] [Finite G]

namespace Frame

lemma mark (f : Frame X p K b) (w : T → I → ℕ) (t : T) (i : I) :
    points X K b w i (X t i) = toLex (1,w t i) := by
  have e : ∃ s, X s i = X t i := ⟨t,rfl⟩
  rw [points,dite_eq_left e,f.unique e.choose_spec.subset]

lemma strict (f : Frame X p K b) (w : T → I → ℕ) (i : I) :
    StrictMono (points X K b w i) := by
  classical
  intro A B h
  have n := ncard_lt_ncard h
  by_cases a : Ready X K b i A
  · have u : ¬ ∃ t, X t i = B := by
      rintro ⟨t,rfl⟩
      exact h.2 (f.minimal a h.1)
    rw [points,points,dite_eq_right u,ite_eq_left (a.up h.1)]
    split
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega))
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,n⟩)
  have u : ¬ ∃ t, X t i = A := by
    rintro ⟨t,rfl⟩
    exact a (ready_own _ _ _ _ _)
  rw [points,dite_eq_right u,ite_eq_right a,points]
  split_ifs
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega))
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega))
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,n⟩)

lemma above (f : Frame X p K b) (w : T → I → ℕ) (t : T)
    (h : points X K b w i (X t i) ≤ points X K b w i A) : Ready X K b i A := by
  by_contra n
  have u : ¬ ∃ s, X s i = A := by
    rintro ⟨s,rfl⟩
    exact n (ready_own _ _ _ _ _)
  rw [f.mark,points,dite_eq_right u,ite_eq_right n] at h
  exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega)) : toLex (0,A.ncard) <
    toLex (1,w t i)).not_ge h

lemma accept (f : Frame X p K b) (w : T → I → ℕ) (a : A ⊆ X t j) :
    points X K b w i A ≤ points X K b w i (X t i) ↔
      (Near b (X t j) A → i ∈ covered (K t) j (X t j \ A)) := by
  classical
  by_cases e : i = j
  · subst j
    exact iff_of_true ((f.strict w i).monotone a)
      (fun _ ↦ (f.fits t).free ((f.valid t).rows i).own A)
  have u : ¬ ∃ s, X s i = A := by
    rintro ⟨s,rfl⟩
    exact e (f.identify (show Near b (X s i) (X s i) by simp [Near]) a).2
  rw [f.mark,points,dite_eq_right u]
  constructor
  · intro q near
    by_contra n
    have r : Ready X K b i A := ⟨t,j,near,.inr n⟩
    rw [ite_eq_left r] at q
    exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega)) : toLex (1,w t i) <
      toLex (2,A.ncard)).not_ge q
  intro q
  have no : ¬ Ready X K b i A := by
    rintro ⟨s,l,c⟩
    obtain ⟨rfl,rfl⟩ := f.identify c.1 a
    exact e (c.2.resolve_right (not_not.mpr (q c.1))).1.symm
  rw [ite_eq_right no]
  exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; omega))).le

theorem records (f : Frame X p K b) (w : T → I → ℕ) (t : T) :
    Records (p t) (points X K b w) (X t) := by
  intro j S l
  constructor
  · rintro ⟨D,d,h,r⟩
    by_cases a : D.ncard ≤ b
    · have z : X t j \ (X t j \ D) = D := by ext; grind
      have sub : S ⊆ covered (K t) j D := by
        intro i m
        have q := (f.accept w (j := j) sdiff_subset).mp (r i m)
        rwa [Near,z,imp_iff_right a] at q
      exact (((f.valid t).rows j).mono sub).trans (((f.fits t).cost j D d).trans h)
    exact (f.bound t j S).trans (by omega)
  intro a
  refine ⟨_,(f.fits t).sub j S,((f.fits t).size j S).trans_le a,fun i m ↦
    (f.accept w (j := j) sdiff_subset).mpr fun _ ↦ ?_⟩
  exact ⟨S,m,fun _ h ↦ ⟨(f.fits t).sub j S h,fun n ↦ n.2 h⟩⟩

end Frame
end FairMany.Deletion
