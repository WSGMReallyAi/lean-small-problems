module

public import LeanSmallProblems.FairTriadSingle
public import LeanSmallProblems.FairWeaveLimit

/-! Three agents, arbitrary positive deletion budget, arbitrary strictly
increasing utilities. Incomparable bundles are allowed to tie. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k : ℕ}

/-- No family of three simultaneous failed rows can satisfy the
one-spare reallocation constraints. -/
theorem impossible (hu : ∀ i, StrictMono (u i)) (n : Nat.card I = 3)
    (hk : 3 ≤ k) (m : Nat.card G ≤ 2 * k + 3)
    {F : I → Set G} {M : I → I → Set G} (h : Schedule u k F M) : False := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  obtain ⟨a⟩ := this
  let S := {X : Set G | ∃ i, u i (F i) ≤ u i X}
  obtain ⟨X,⟨i,pay⟩,least⟩ := Set.Finite.exists_minimalFor Set.ncard S (toFinite _)
    ⟨F a,a,le_rfl⟩
  have pos := (h.row i).pays hu (quota_zero (hu i) (by omega : 0 < k)) pay
  have r : Rows u k X.ncard F M :=
    ⟨h,hu,m,hk,pos,fun j A v ↦ le_of_not_gt fun g ↦
      g.not_ge (least (j := A) ⟨j,v⟩ g.le)⟩
  obtain ⟨j,l,t⟩ := others n i
  by_cases one : X.ncard = 1
  · rw [one] at r
    obtain ⟨x,rfl⟩ := ncard_eq_one.mp one
    exact no_hot r t ⟨x,pay⟩
  have two : 2 ≤ X.ncard := by omega
  obtain ⟨_,q,z⟩ := border r two t pay rfl
  obtain ⟨v,w,g⟩ := others n q
  exact four_cells r two g z

theorem twice (hu : ∀ i, StrictMono (u i)) (n : Nat.card I = 3)
    (hk : 0 < k) (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  by_cases small : k ≤ 4
  · exact twice_four hu hk small m
  by_contra no
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  exact impossible hu n (by omega : 3 ≤ k) (by omega) h

theorem thirteen (hu : ∀ i, StrictMono (u i)) (n : Nat.card I = 3)
    (m : Nat.card G ≤ 13) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  twice hu n (by omega) (by omega)

open Affine in
theorem first (hk : 0 < k) : 3 + 2 * k < firstBad 3 k := by
  apply (universal_iff_lt (by decide : 2 ≤ 3)).mp
  apply (uniform_cover_iff k).mpr
  intro u hu
  exact twice hu (by simp) hk (by simp)

end FairMany.Triad
