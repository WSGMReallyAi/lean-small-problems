module

public import LeanSmallProblems.FairReserveBound

/-! A pair with arbitrary deletion families indexed by the target.
The same exceptional good can be used by every pair. -/
@[expose] public section
namespace FairMany.Reserve
open Set

structure Pair (G : Type*) where
  M : Set G
  W : Bool → Set G
  z : G
  allow : Bool → Set G → Prop
  outside : z ∉ M
  sub : ∀ i, W i ⊆ M
  apart : ∀ i, Disjoint (W i) (W (!i))

namespace Pair
variable {G : Type*} (P : Pair G) (F : Bool → Set G) (i : Bool) {A B : Set G}

def T := P.M \ P.W i

def center := P.T true ∩ P.T false

structure Safe : Prop where
  empty : ∀ i, P.allow i ∅
  wing : ∀ i D, P.allow i D → ¬ P.W i ⊆ D
  core : ∀ i D E, P.allow i D → P.allow (!i) E → ¬ P.center ⊆ D ∪ E

def Marks := ∀ i, (F i).Nonempty ∧ F i ⊆ P.W (!i)

def Ticket (A : Set G) :=
  P.W i ⊆ A ∧ (A ∩ insert P.z (F i)).Nonempty

def Residue (A : Set G) :=
  ∃ D, P.allow (!i) D ∧ P.T i \ D ⊆ A

open Classical in
noncomputable def grade (A : Set G) :=
  if P.T (!i) ⊆ A then 3
  else if P.Residue i A then 2
  else if P.Ticket F i A then 1 else 0

lemma premium (h : P.T (!i) ⊆ A) : P.grade F i A = 3 := by simp [grade,h]

lemma heavy (h : P.Residue i A) : 2 ≤ P.grade F i A := by
  rw [grade,ite_eq_left h]; split <;> decide

lemma redeem (h : P.Ticket F i A) : 1 ≤ P.grade F i A := by
  rw [grade,ite_eq_left h]; split_ifs <;> decide

lemma lower (a : ¬ P.T (!i) ⊆ A) (b : ¬ P.Residue i A) : P.grade F i A < 2 := by
  rw [grade,ite_eq_right a,ite_eq_right b]; split <;> decide

lemma grade_mono : Monotone (P.grade F i) := by
  intro A B h
  rw [grade]
  split
  · rename_i p; exact (P.premium F i (p.trans h)).ge
  split
  · rename_i p
    obtain ⟨D,t,r⟩ := p
    exact P.heavy F i ⟨D,t,r.trans h⟩
  split
  · rename_i p
    exact P.redeem F i ⟨p.1.trans h,p.2.mono (inter_subset_inter h Subset.rfl)⟩
  exact Nat.zero_le _

lemma central : P.center ⊆ P.T i := by
  cases i
  · exact inter_subset_right
  exact inter_subset_left

lemma no_both (s : P.Safe) (d : Disjoint A B)
    (a : P.Residue i A) (b : P.Residue (!i) B) : False := by
  obtain ⟨D,u,p⟩ := a
  obtain ⟨E,v,q⟩ := b
  apply s.core (!i) D E u v
  intro x t
  by_contra n
  exact disjoint_left.mp d (p ⟨P.central i t,fun e ↦ n (.inl e)⟩)
    (q ⟨P.central _ t,fun e ↦ n (.inr e)⟩)

lemma no_wing (s : P.Safe) (d : Disjoint A B) (a : P.W i ⊆ A) :
    ¬ P.Residue (!i) B := by
  rintro ⟨D,u,p⟩
  rw [Bool.not_not] at u
  apply s.wing i D u
  intro x h
  by_contra n
  exact disjoint_left.mp d (a h)
    (p ⟨⟨P.sub i h,fun t ↦ disjoint_left.mp (P.apart i) h t⟩,n⟩)

lemma exclude (s : P.Safe) (d : Disjoint A B)
    (fair : ∃ D, P.allow i D ∧
      value (P.grade F) (!i) (A \ D) ≤ value (P.grade F) (!i) B) :
    ¬ P.T (!i) ⊆ A := by
  intro t
  obtain ⟨D,size,le⟩ := fair
  have big : P.Residue (!i) (A \ D) :=
    ⟨D,by simpa using size,sdiff_subset_sdiff t Subset.rfl⟩
  have small := P.no_wing i s d (show P.W i ⊆ A from fun x h ↦
    t ⟨P.sub i h,fun u ↦ disjoint_left.mp (P.apart i) h u⟩)
  have no : ¬ P.T (!(!i)) ⊆ B := by
    intro b
    exact P.no_both (!i) s (d.mono_left sdiff_subset) big
      ⟨∅,s.empty _,sdiff_subset.trans b⟩
  exact (gain (v := P.grade F) ((P.lower F _ no small).trans_le (P.heavy F _ big))).not_ge le

lemma ticket_blocks (s : P.Safe) (m : P.Marks F) (d : Disjoint A B) (a : P.Ticket F i A)
    (b : ¬ P.T (!(!i)) ⊆ B) : P.grade F (!i) B = 0 := by
  have n : ¬ P.Ticket F (!i) B := by
    rintro ⟨w,y,hy,t⟩
    obtain ⟨x,hx,q⟩ := a.2
    have l : x = P.z := q.resolve_right (fun z ↦
      disjoint_left.mp d hx (w ((m i).2 z)))
    have u : y = P.z := t.resolve_right (fun z ↦ disjoint_left.mp d
      (a.1 (by simpa using (m (!i)).2 z)) hy)
    exact disjoint_left.mp d (l ▸ hx) (u ▸ hy : P.z ∈ B)
  rw [grade,ite_eq_right b,ite_eq_right (P.no_wing i s d a.1),ite_eq_right n]

lemma one_low (s : P.Safe) (m : P.Marks F) (d : Disjoint A B)
    (a : ¬ P.T (!i) ⊆ A) (b : ¬ P.T (!(!i)) ⊆ B) :
    P.grade F i A = 0 ∨ P.grade F (!i) B = 0 := by
  by_cases u : P.Ticket F i A
  · exact .inr (P.ticket_blocks F i s m d u b)
  by_cases t : P.Ticket F (!i) B
  · exact .inl (by simpa using P.ticket_blocks F (!i) s m d.symm t (by simpa))
  rw [grade,grade,ite_eq_right a,ite_eq_right b,ite_eq_right u,ite_eq_right t]
  by_cases r : P.Residue i A
  · exact .inr (ite_eq_right (P.no_both i s d r))
  exact .inl (ite_eq_right r)

end Pair
end FairMany.Reserve
