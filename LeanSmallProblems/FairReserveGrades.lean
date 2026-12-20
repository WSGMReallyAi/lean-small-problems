module

public import LeanSmallProblems.FairReserveRange

/-! Rigidity of grade and size at the least cardinality parameters. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {G I : Type*} {k : ℕ} {P : Pair G} {F : Bool → Set G}
  {i : Bool} {A B : Set G}

structure Standard (P : Pair G) (k : ℕ) : Prop where
  safe : P.Safe
  rule : ∀ i E, P.allow i E ↔ E.ncard ≤ k
  wing : ∀ i, (P.W i).ncard = k+1
  size : P.M.ncard = 4*k+3

namespace Standard

lemma top_iff (P : Pair G) (F : Bool → Set G) (i) (A) :
    3 ≤ P.grade F i A ↔ P.T (!i) ⊆ A := by
  rw [Pair.grade]; split_ifs <;> tauto

lemma max_grade (P : Pair G) (F : Bool → Set G) (i) (A) :
    P.grade F i A ≤ 3 := by
  rw [Pair.grade]; split_ifs <;> decide

lemma other_zero (s : Standard P k) (m : P.Marks F) (d : Disjoint A B)
    (high : 2 ≤ P.grade F i A) (nz : P.z ∉ B) : P.grade F (!i) B = 0 := by
  by_cases t : P.T (!i) ⊆ A
  · have sub := d.symm.mono_right t
    have q : P.W i ⊆ P.T (!i) :=
      fun x h ↦ ⟨P.sub _ h,fun b ↦ disjoint_left.mp (P.apart _) h b⟩
    have n : ¬ P.Ticket F (!i) B := by
      rintro ⟨_,x,h,rfl|u⟩
      · exact nz h
      exact disjoint_left.mp sub h (q (by simpa using (m (!i)).2 u))
    have a : ¬ P.T (!(!i)) ⊆ B := by
      intro e
      exact P.no_both (!i) s.safe d ⟨∅,s.safe.empty _,sdiff_subset.trans t⟩
        ⟨∅,s.safe.empty _,sdiff_subset.trans e⟩
    rw [Pair.grade,ite_eq_right a,ite_eq_right (P.no_wing _ s.safe d (q.trans t)),ite_eq_right n]
  have r : P.Residue i A := by_contra fun h ↦ (P.lower F i t h).not_ge high
  have b : ¬ P.T (!(!i)) ⊆ B := by
    intro e
    have a : P.T i ⊆ B := by simpa using e
    have c : P.W (!i) ⊆ P.T i :=
      fun x h ↦ ⟨P.sub _ h,fun z ↦ disjoint_left.mp (P.apart i) z h⟩
    exact (P.no_wing (!i) s.safe d.symm (c.trans a)) (by simpa)
  exact (P.one_low F i s.safe m d t b).resolve_left (by omega)

variable [Finite G]

lemma length (s : Standard P k) (i) : (P.T i).ncard = 3*k+2 := by
  have h := ncard_sdiff_add_ncard_of_subset (P.sub i)
  rw [s.size,s.wing] at h
  unfold Pair.T; omega

lemma second (s : Standard P k) (h : 2 ≤ P.grade F i A) : 2*k+2 ≤ A.ncard := by
  by_cases t : P.T (!i) ⊆ A
  · have := ncard_le_ncard t
    rw [s.length] at this; omega
  have r : P.Residue i A := by_contra fun l ↦ (P.lower F i t l).not_ge h
  have a := (Pair.residue_iff (K := fun _ ↦ k) s.rule _ _).mp r
  rw [s.length] at a
  have := ncard_inter_le_ncard_left A (P.T i)
  omega

lemma first (s : Standard P k) (m : P.Marks F) (h : 1 ≤ P.grade F i A) :
    k+2 ≤ A.ncard := by
  by_cases t : 2 ≤ P.grade F i A
  · have := s.second t; omega
  have a : P.Ticket F i A := by
    rw [Pair.grade] at h t
    split_ifs at h t <;> first | assumption | omega
  obtain ⟨x,u,r⟩ := a.2
  have z : P.W i ⊂ A := by
    refine ⟨a.1,fun b ↦ ?_⟩
    rcases r with rfl|p
    · exact P.outside (P.sub _ (b u))
    exact disjoint_left.mp (P.apart _) (b u) ((m i).2 p)
  have := ncard_lt_ncard z
  rw [s.wing] at this; omega

lemma small (s : Standard P k) (b : A.ncard ≤ 2 * k + 1) (n : ¬ P.Ticket F i A) :
    P.grade F i A = 0 := by
  have t : ¬ 2 ≤ P.grade F i A := fun h ↦ by have := s.second h; omega
  rw [Pair.grade] at t ⊢
  split_ifs at * <;> first | contradiction | omega

end Standard
end FairMany.Reserve
