module

public import LeanSmallProblems.FairSceneSpectrum

/-! Exact width when at most two deletions suffice. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function
variable {I H : Type} {j : I} {f : Set I → ℕ}

def Peaks (f : Set I → ℕ) := {S | Maximal (fun A ↦ f A = 1) S}

lemma Witness.peaks [Finite H] {W : Set I → Set H} (w : Witness f W) (r : Row j f) :
    (Peaks f).ncard ≤ Nat.card H := by
  classical
  choose g one using fun S : Peaks f ↦ ncard_eq_one.mp ((w.size S.val).trans S.property.1)
  let C (x : H) := {i | ∃ A, i ∈ A ∧ W A ⊆ {x}}
  have eq (S : Peaks f) : C (g S) = S.val := by
    have sub : S.val ⊆ C (g S) := fun _ a ↦ ⟨_,a,(one S).subset⟩
    have le : f (C (g S)) ≤ 1 := (w.cost _).trans_eq (ncard_singleton _)
    have ge : 1 ≤ f (C (g S)) := S.property.1.ge.trans (r.mono sub)
    exact Subset.antisymm (S.property.2 (le_antisymm le ge) sub) sub
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective g fun a b e ↦
    Subtype.ext ((eq a).symm.trans ((congrArg C e).trans (eq b)))

variable [Finite I]

lemma peak {S : Set I} (h : f S = 1) :
    ∃ P : Peaks f, S ⊆ P.val := by
  obtain ⟨P,⟨b,d⟩,m⟩ := Set.Finite.exists_maximalFor id {A | f A = 1 ∧ S ⊆ A}
    (toFinite _) ⟨S,h,Subset.rfl⟩
  exact ⟨⟨P,b,fun _ a c ↦ m ⟨a,d.trans c⟩ c⟩,d⟩

theorem Row.binary_room (r : Row j f) (h : f univ ≤ 2) :
    Room f (max (f univ) (Peaks f).ncard) := by
  classical
  let m := max (f univ) (Peaks f).ncard
  let := Fintype.ofFinite (Peaks f)
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α := Peaks f) (β := Fin m)
    (by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_fin]
        exact le_max_right _ _)
  have make (S : Set I) : ∃ A : Set (Fin m), A.ncard = f S ∧
      (f S = 1 → ∃ P : Peaks f, S ⊆ P.val ∧ A = {g P}) := by
    by_cases e : f S = 1
    · obtain ⟨P,a⟩ := peak e
      exact ⟨{g P},by simp [e],fun _ ↦ ⟨P,a,rfl⟩⟩
    have le : f S ≤ (univ : Set (Fin m)).ncard := by
      rw [ncard_univ,Nat.card_fin]
      exact (r.mono (subset_univ S)).trans (le_max_left _ _)
    obtain ⟨A,_,b⟩ := exists_subset_card_eq le
    exact ⟨A,b,fun a ↦ False.elim (e a)⟩
  choose W size label using make
  refine ⟨Fin m,inferInstance,Nat.card_fin _,W,size,fun D ↦ ?_⟩
  let U := {i | ∃ S, i ∈ S ∧ W S ⊆ D}
  by_cases big : 2 ≤ D.ncard
  · exact (r.mono (subset_univ U)).trans (h.trans big)
  have le {S} (s : W S ⊆ D) : f S ≤ D.ncard := (size S).ge.trans (ncard_le_ncard s)
  by_cases a : ∃ S, W S ⊆ D ∧ f S = 1
  · obtain ⟨S,s,z⟩ := a
    obtain ⟨P,_,e⟩ := label S z
    have one := le s
    have sub : U ⊆ P.val := by
      rintro i ⟨A,b,c⟩
      have lim := le c
      by_cases t : f A = 1
      · obtain ⟨Q,u,v⟩ := label A t
        have eq : g Q = g P := (ncard_le_one_iff (toFinite D)).mp (by omega : D.ncard ≤ 1)
          (c (by rw [v]; simp)) (s (by rw [e]; simp))
        rw [g.injective eq] at u
        exact u b
      have m0 := r.add P.val A
      have m1 := r.mono (show P.val ⊆ P.val ∪ A from subset_union_left)
      have z1 := P.property.1
      exact P.property.2 (show f (P.val ∪ A) = 1 by omega) subset_union_left (.inr b)
    exact (r.mono sub).trans (P.property.1.le.trans (by omega))
  let L := {S | W S ⊆ D}
  let := Fintype.ofFinite L
  have zero (S : L) : f S.val = 0 := by
    have := le S.property
    have n : f S.val ≠ 1 := fun e ↦ a ⟨S.val,S.property,e⟩
    omega
  have sub : U ⊆ ⋃ S : L, S.val := by
    rintro i ⟨A,b,c⟩; exact mem_iUnion.mpr ⟨⟨A,c⟩,b⟩
  refine (r.mono sub).trans ((r.union_le _).trans ?_)
  simp [zero]

theorem Row.binary_width (r : Row j f) (h : f univ ≤ 2) :
    width f = max (f univ) (Peaks f).ncard := by
  have a := r.binary_room h
  refine le_antisymm a.minimal (max_le a.attain.lower ?_)
  obtain ⟨H,_,e,W,w⟩ := a.attain
  exact (w.peaks r).trans_eq e

end FairMany.Deletion
