module

public import LeanSmallProblems.FairBetween
public import LeanSmallProblems.FairSurplus

/-! A large set safe at a common floor would force every failed
package in the entire schedule to be that same set. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {F : I → Set G} {M : I → I → Set G} {k d : ℕ}

/-- A demand on the d-th layer, independent of which row is consulted. -/
def FloorDemand (u : I → Set G → R) (F : I → Set G) (d : ℕ) (A : Set G) :=
  A.ncard = d ∧ ∃ q, u q (F q) < u q A

/-- Every (k+d+1)-set contains a d-set exceeding at least one floor. -/
theorem Growing.Schedule.no_core (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (P : Set G) (size : P.ncard = k + d + 1) (i : I) :
    ∃ A ⊆ P, FloorDemand u F d A := by
  by_contra none
  have safe (A : Set G) (a : A ⊆ P) (c : A.ncard ≤ d) : Safe u F A := by
    obtain ⟨C,b,g,e⟩ := exists_subsuperset_card_eq a c (by omega : d ≤ P.ncard)
    exact fun q ↦ ((hu q).monotone b).trans (le_of_not_gt fun w ↦ none ⟨C,g,e,q,w⟩)
  have same (j) : M j j = P := by
    have r := h.row j
    have ne (l) := (ncard_pos (by toFinite_tac)).mp
      ((h.row l).pays hu (quota_zero (hu l) (by omega)) (r.base l))
    have avoid (l) (_ : l ∉ (∅ : Set I)) (x) (out : x ∉ Pᶜ) : M j l ≠ {x} := by
      have a : x ∈ P := by simpa using out
      obtain ⟨y,p,n⟩ := not_subset.mp (show ¬ P ⊆ {x} from fun sub ↦ by
        have := ncard_le_ncard sub; rw [ncard_singleton] at this; omega)
      have low := safe {y,x} (insert_subset p (singleton_subset_iff.mpr a)) (by
        have := ncard_insert_le y ({x} : Set G)
        rw [ncard_singleton] at this; omega) l
      have v := r.base l
      intro e
      rw [e] at v
      exact (hu l (ssubset_insert n)).not_ge (low.trans v)
    have cost := weight_bound r.part.1 Pᶜ ∅ ne avoid j
    rw [compl_empty,ncard_univ] at cost
    have := ncard_add_ncard_compl P
    have lim : (M j j).ncard + (M j j ∩ Pᶜ).ncard ≤ k + d + 1 := by omega
    have big := fail_large hu r.bad
    have full : k + d < (M j j).ncard := by
      by_contra! small
      have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (M j j) P
      rw [Set.sdiff_eq] at cnt
      obtain ⟨A,sub,_,a⟩ := exists_subset_ncard_eq
        (show (M j j).ncard - k ≤ (M j j ∩ P).ncard by omega)
      exact threat (r.base) r.bad (show (M j j).ncard = k + A.ncard by omega)
        (sub.trans inter_subset_left) le_rfl (safe A (sub.trans inter_subset_right) (by omega))
    have sub : M j j ⊆ P := by
      intro x a
      by_contra z
      have pos := (ncard_pos (s := M j j ∩ Pᶜ) (by toFinite_tac)).mpr ⟨x,a,z⟩
      omega
    exact eq_of_subset_of_ncard_le sub (by omega)
  have r := h.row i
  obtain ⟨A,sub,_,sz⟩ := exists_subset_ncard_eq (show d+1 ≤ P.ncard by omega)
  have cnt : (M i i).ncard = k + A.ncard := by rw [same]; omega
  apply threat r.base r.bad cnt (by rw [same]; exact sub) le_rfl
  intro l
  exact (h.row l).pieces (A := A) (by
    rw [same]; exact ⟨sub,fun z ↦ by have := ncard_le_ncard z; omega⟩)

/-- A second way to find a hot d-set: always inside the chosen
owner's package even when the required residual has size d+1. -/
theorem Growing.Schedule.hot_owner (h : Schedule u k F M) (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d) (i : I) :
    ∃ A ⊆ M i i, FloorDemand u F d A := by
  have r := h.row i
  have big := fail_large hu r.bad
  by_cases large : k + d + 1 ≤ (M i i).ncard
  · obtain ⟨P,p,_,c⟩ := exists_subset_ncard_eq large
    obtain ⟨A,a,w⟩ := h.no_core hu hd dk m P c i
    exact ⟨A,a.trans p,w⟩
  obtain ⟨A,sub,_,sz⟩ := exists_subset_ncard_eq (show d ≤ (M i i).ncard by omega)
  have bad := threat r.base r.bad
    (show (M i i).ncard = k + ((M i i).ncard - k) by omega) sub (by omega)
  unfold Safe at bad
  push Not at bad
  exact ⟨A,sub,sz,bad⟩

end FairMany
