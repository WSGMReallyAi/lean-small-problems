module

public import LeanSmallProblems.FairReturn

/-! Rank cuts for a common order of single-item substitutions.
Ties are allowed, and the ranking need only control short packages. -/
@[expose] public section
namespace FairMany
open Set

variable {G R L : Type*} [LinearOrder R] [LinearOrder L] [Finite G]
  {v : Set G → R} {w : G → L} {k : ℕ} {A B : Set G}

/-- Only substitutions in packages up to the specified size are tested. -/
def Responsive (v : Set G → R) (w : G → L) (t : ℕ) :=
  ∀ P : Set G, P.ncard < t → ∀ x ∉ P, ∀ y ∉ P, w x ≤ w y →
    v (insert x P) ≤ v (insert y P)

/-- Substitutions on one cardinality layer only. -/
def OnLayer (v : Set G → R) (w : G → L) (k : ℕ) :=
  ∀ P : Set G, P.ncard + 1 = k → ∀ x ∉ P, ∀ y ∉ P, w x ≤ w y →
    v (insert x P) ≤ v (insert y P)

/-- All changes may be performed in sequence, with the rest of the
package carried along throughout. -/
lemma OnLayer.compare (ord : OnLayer v w k) (sz : A.ncard = B.ncard) (cap : B.ncard = k)
    (cross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, w x ≤ w y) : v A ≤ v B := by
  classical
  let D := {P : Set G | P.ncard = B.ncard ∧ v A ≤ v P ∧ P \ B ⊆ A ∧ A ∩ B ⊆ P}
  obtain ⟨P,⟨p,g,lo,hi⟩,mn⟩ := Set.Finite.exists_minimalFor (fun P ↦ P \ B)
    D (by toFinite_tac) ⟨A,sz,le_rfl,sdiff_subset,inter_subset_left⟩
  by_cases sub : P ⊆ B
  · rwa [eq_of_subset_of_ncard_le sub p.ge] at g
  obtain ⟨x,a,b⟩ := not_subset.mp sub
  obtain ⟨y,d,e⟩ := not_subset.mp (show ¬ B ⊆ P from
    fun h ↦ sub (eq_of_subset_of_ncard_le h p.le).ge)
  have low : w x ≤ w y := cross x ⟨lo ⟨a,b⟩,b⟩ y ⟨d,fun r ↦ e (hi ⟨r,d⟩)⟩
  have cnt := ncard_sdiff_singleton_of_mem a
  have pos := (ncard_pos (by toFinite_tac)).mpr (show P.Nonempty from ⟨x,a⟩)
  have out : y ∉ P \ {x} := fun t ↦ e t.1
  have up := ord (P \ {x}) (by omega) x (by simp) y out low
  rw [insert_sdiff_singleton,insert_eq_of_mem a] at up
  have mem : insert y (P \ {x}) ∈ D := by
    refine ⟨by rw [ncard_insert_of_notMem out]; omega,g.trans up,?_,?_⟩
    · rintro z ⟨rfl|h,n⟩
      · exact False.elim (n d)
      exact lo ⟨h.1,n⟩
    exact fun z h ↦ .inr ⟨hi h,fun t ↦ b ((mem_singleton_iff.mp t) ▸ h.2)⟩
  have inc : insert y (P \ {x}) \ B ⊆ P \ B := by
    rintro z ⟨rfl|h,n⟩
    · exact False.elim (n d)
    exact ⟨h.1,n⟩
  have bad : x ∈ insert y (P \ {x}) := (mn mem inc (show x ∈ P \ B from ⟨a,b⟩)).1
  simp [show x ≠ y from fun h ↦ b (h ▸ d)] at bad

lemma Responsive.compare (ord : Responsive v w k) (sz : A.ncard = B.ncard) (cap : B.ncard ≤ k)
    (cross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, w x ≤ w y) : v A ≤ v B :=
  OnLayer.compare (k := B.ncard) (w := w) (fun P t ↦ ord P (by omega)) sz rfl cross

namespace Growing

structure RankCut (w : G → L) (k : ℕ) (B : Set G) (r : L) : Prop where
  low : ∃ A ⊆ B, A.ncard + k = B.ncard ∧ (∀ x ∈ A, w x ≤ r) ∧ ∀ y ∈ B \ A, r ≤ w y
  high : ∃ C ⊆ B, C.ncard = k + 1 ∧ ∀ y ∈ C, r ≤ w y

/-- Use the (k + 1)-st largest rank as pivot, without breaking ties. -/
theorem rank_cut (w : G → L) (large : k < B.ncard) : ∃ r, RankCut w k B r := by
  classical
  let U x := {y ∈ B | w x ≤ w y}
  let E := {x ∈ B | k < (U x).ncard}
  obtain ⟨z,hz,mz⟩ := Set.Finite.exists_minimalFor w B (by toFinite_tac)
    ((ncard_pos (by toFinite_tac)).mp (by omega))
  have sub : B ⊆ U z := fun y a ↦ ⟨a,le_of_not_gt fun g ↦ g.not_ge (mz a g.le)⟩
  obtain ⟨x,⟨hx,h⟩,mx⟩ := Set.Finite.exists_maximalFor w E (by toFinite_tac)
    ⟨z,hz,large.trans_le (ncard_le_ncard sub)⟩
  let V := {y ∈ B | w x < w y}
  have small : V.ncard ≤ k := by
    by_contra! g
    obtain ⟨y,⟨a,b⟩,my⟩ := Set.Finite.exists_minimalFor w V (by toFinite_tac)
      ((ncard_pos (by toFinite_tac)).mp (by omega))
    have s : V ⊆ U y := fun l t ↦ ⟨t.1,le_of_not_gt fun e ↦ e.not_ge (my t e.le)⟩
    exact b.not_ge (mx (j := y) ⟨a,g.trans_le (ncard_le_ncard s)⟩ b.le)
  obtain ⟨D,vd,du,d⟩ := exists_subsuperset_card_eq
    (show V ⊆ U x from fun _ p ↦ ⟨p.1,p.2.le⟩) small h.le
  obtain ⟨C,c,_,n⟩ := exists_subset_ncard_eq (show k + 1 ≤ (U x).ncard from h)
  have db : D ⊆ B := fun _ t ↦ (du t).1
  have := ncard_sdiff_add_ncard_of_subset db
  exact ⟨w x,⟨⟨B \ D,sdiff_subset,by omega,fun y a ↦ le_of_not_gt fun g ↦
    a.2 (vd ⟨a.1,g⟩),fun y a ↦ (du (by_contradiction fun g ↦ a.2 ⟨a.1,g⟩)).2⟩,
    C,fun _ t ↦ (c t).1,n,fun _ t ↦ (c t).2⟩⟩

end Growing
end FairMany
