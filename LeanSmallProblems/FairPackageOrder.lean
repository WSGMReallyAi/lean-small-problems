module

public import LeanSmallProblems.FairSafeCore
public import LeanSmallProblems.FairTwoExtra

/-! Descent on a single layer. The rank only has to respect strict
comparisons against all proper parts of one (k+1)-set. -/
@[expose] public section
namespace FairMany
open Set Growing

variable {I G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite I] [Finite G]
  [Nonempty I] {u : I → Set G → R} {k d : ℕ}

/-- Whenever a d-set beats all proper parts of a (k+1)-set, it must
outrank its d-subsets. Rankings of the other layers are immaterial. -/
theorem package_test (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (w : Set G → L)
    (test : ∀ i (X C B : Set G), X.ncard = d → C.ncard = d → C ⊆ B →
      B.ncard = k + 1 → w X ≤ w C → ∃ D, D ⊂ B ∧ u i X ≤ u i D) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  let P := {A : Set G | FloorDemand u F d A}
  have ne : P.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨A,_,a⟩ := h.hot_owner hu hd dk m i
    exact ⟨A,a⟩
  obtain ⟨X,⟨x,q,gain⟩,mn⟩ := Set.Finite.exists_minimalFor w P (by toFinite_tac) ne
  obtain ⟨C,c,e⟩ := h.hot_owner hu hd dk m q
  have le : w X ≤ w C := le_of_not_gt fun g ↦ g.not_ge (mn e g.le)
  obtain ⟨B,a,b,n⟩ := exists_subsuperset_card_eq c
    (by have := e.1; omega : C.ncard ≤ k+1) (fail_large hu (h.row q).bad)
  obtain ⟨D,p,v⟩ := test q X C B x e.1 a n le
  exact gain.not_ge (v.trans ((h.row q).pieces (p.trans_subset b)))

/-- It suffices to have a common strict refinement at size d alone. -/
theorem package_order (hu : ∀ i, StrictMono (u i))
    (hd : 2 ≤ d) (dk : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (w : Set G → L)
    (ord : ∀ i (X C : Set G), X.ncard = d → C.ncard = d → u i C < u i X → w C < w X) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply package_test hu hd dk m w
  intro i X C B x c sub size le
  exact ⟨C,⟨sub,fun p ↦ by have := ncard_le_ncard p; omega⟩,
    le_of_not_gt fun g ↦ (ord i X C x c g).not_ge le⟩

theorem same_size (hu : ∀ i, StrictMono (u i))
    (hk : 0 < k) (m : Nat.card G ≤ Nat.card I + 2 * k)
    (w : Set G → L)
    (ord : ∀ i (X C : Set G), X.ncard = k → C.ncard = k → u i C < u i X → w C < w X) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases e : k = 1
  · subst k
    obtain ⟨Y,a,b,p,f⟩ := two_extra (by omega : Nat.card G ≤ Nat.card I + 2) hu
    exact ⟨Y,⟨a,b⟩,p,f⟩
  exact package_order hu (by omega) le_rfl (by omega) w ord

theorem ten_packages (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (w : Set G → L)
    (ord : ∀ i (X C : Set G), X.ncard = 5 → C.ncard = 5 → u i C < u i X → w C < w X) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  same_size hu (by omega) (by omega) w ord

end FairMany
