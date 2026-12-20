module

public import LeanSmallProblems.FairPoolOddBound

/-! One single-unit source may coexist with any number of pairs
of receivers and double-unit sources. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G]

def SingleStock (P : PairBlock G k) (z : G) := P.M \ P.center ∪ {z}

lemma single_split (P : PairBlock G k) (hk : 0 < k) (mark : P.z ∈ C)
    (sep : Disjoint P.M C) {z : G} (hz : z ∈ C) :
    ∃ A B, Disjoint A B ∧ A ∪ B = P.SingleStock z ∧ P.Quiet C A B ∧ P.Priced C A B := by
  let A := insert z (P.W true)
  let B := P.W false
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ (rfl|t) y
    · exact disjoint_left.mp sep (P.sub _ y) hz
    exact disjoint_left.mp (P.apart true) t y
  have e : A ∪ B = P.SingleStock z := by
    unfold SingleStock center A B
    rw [sdiff_sdiff_right_self,inter_eq_self_of_subset_right
      (union_subset (P.sub true) (P.sub false)),union_singleton,insert_union]
  obtain ⟨a,m,c⟩ := P.selected sep hz (P.sub true)
  have ha : P.localSize A = k + 1 := a.trans (P.small true)
  have hb : P.localSize B = k + 1 := by
    unfold localSize B; rw [inter_eq_self_of_subset_left (P.sub _),P.small]
  have n : B.ncard = k + 1 := P.small false
  have u : A.ncard = k + 2 := m.trans (by rw [P.small])
  have l := P.rank_three hk true (A := A) (subset_insert _ _)
    (show (A ∩ C).Nonempty from ⟨z,mem_insert _ _,hz⟩) (by omega)
  have out : Disjoint B C := sep.mono_left (P.sub false)
  have r : P.rank C false B = 1 := by
    rw [P.rank_empty false out]
    exact le_antisymm (P.tiny hk (P.sub false) (by rw [P.small]; omega))
      (P.base false Subset.rfl)
  have x := P.rank_cross (C := C) hk true d (subset_insert _ _) (by omega)
  have y : P.rank C false A < 1 := by
    apply P.value_zero hk
    · rw [localSize,P.view_private,← localSize]; omega
    exact fun w ↦ P.wing_absent d.symm (Subset.refl B) (P.from_view (P.sub _) w)
  refine ⟨A,B,d,e,by unfold Quiet; omega,P.price_single hk mark sep l r (by omega)
    (by omega) u n ?_⟩
  rw [used,disjoint_iff_inter_eq_empty.mp out,ncard_empty,add_zero]; exact c

def OddShape (P : PairBlock G k) (C S : Set G) : Prop :=
  (∃ z ∈ C, S = P.SingleStock z) ∨ (P.Shape C S ∧ S.ncard ≤ 6 * k + 3)

theorem Supply.odd_route [Finite I] (s : Supply D C) (hk : 0 < k) {U : I → Set G}
    (p : Partitioned U) (h : ∀ g, (D g).OddShape C (U g)) :
    ∃ X, Perfect D C X ∧ ∀ g, X (g, true) ∪ X (g, false) = U g := by
  have plan (g) : ∃ A B, Disjoint A B ∧ A ∪ B = U g ∧
      (D g).Quiet C A B ∧ (D g).Priced C A B := by
    rcases h g with ⟨z,m,e⟩|⟨t,n⟩
    · rw [e]; exact single_split _ hk (s.mark g) (s.sep g) m
    obtain ⟨A,B,d,e,w,_,l⟩ := (D g).shape_split hk (s.mark g) (s.sep g) t
    exact ⟨A,B,d,e,w,l n⟩
  choose A B dis join peace price using plan
  apply combine_plan hk p _ A B dis join peace
  · intro X full l r
    apply price_efficient full
    intro i
    rw [l,r]; exact price i
  intro g
  rcases h g with ⟨z,_,e⟩|⟨t,_⟩
  · rw [e]
    exact fun _ w ↦ by_contra (fun n ↦ w.2 (.inl ⟨w.1,n⟩))
  rcases t with ⟨m,_⟩|v
  · exact fun _ x ↦ False.elim (x.2 (m x.1))
  exact v.2.2.1

end FairMany.PairBlock
