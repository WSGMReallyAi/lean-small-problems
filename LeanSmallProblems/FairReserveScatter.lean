module

public import LeanSmallProblems.FairReserveCycle

/-! Split every unused wing across two bundles, so that not even
a zero-budget target creates envy. -/
@[expose] public section
namespace FairMany.Reserve
open Set Standard
variable {I G : Type*} [Finite G] {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}
  {a : I} {h : Bool} {X : I × Bool → Set G}

structure Scatter (D : I → Pair G) (F : I → Bool → Set G) (k : ℕ)
    (a : I) (h : Bool) (X : I × Bool → Set G) : Prop where
  full : Partitioned X
  top : 3 ≤ grades D F (a,h) (X (a,h)) ∧ (X (a,h)).ncard = 3*k+2
  small : 1 ≤ grades D F (a,!h) (X (a,!h)) ∧ (X (a,!h)).ncard = k+2
  regular : ∀ j, j ≠ a →
    1 ≤ grades D F (j,h) (X (j,h)) ∧ (X (j,h)).ncard = k+2 ∧
    (X (j,!h)).ncard = 3*k+1 ∧ (∀ i, grades D F i (X (j,!h)) = 0) ∧
    ∀ i, ¬ (D j).W (!h) ⊆ X i

lemma Standard.center (s : Standard (D a) k) : (D a).center.ncard = 2*k+1 := by
  have e := (D a).center_size
  rw [s.size,s.wing,s.wing] at e; omega

lemma Profile.dark (d : Profile D F k) (hk : 0 < k) {j l : I} (e : j ≠ l)
    {E : Set G} (sub : E ⊆ (D l).M) (size : E.ncard = k) (p : I × Bool) :
    grades D F p ((D j).center ∪ E) = 0 := by
  obtain ⟨b,i⟩ := p
  let P := D b
  let B := (D j).center ∪ E
  have c : (D j).center ⊆ (D j).M := ((D j).central true).trans sdiff_subset
  have cut : B ∩ P.M ⊆ (D j).center ∨ (B ∩ P.M).ncard ≤ k := by
    by_cases t : b = j
    · left
      rintro x ⟨u|v,w⟩
      · exact u
      exact False.elim (disjoint_left.mp (d.apart (t ▸ e : b ≠ l)) w (sub v))
    right
    refine le_trans (ncard_le_ncard ?_) size.le
    rintro x ⟨u|v,w⟩
    · exact False.elim (disjoint_left.mp (d.apart t) w (c u))
    exact v
  have small : (B ∩ P.M).ncard ≤ 2*k+1 := cut.elim
    (fun t ↦ (ncard_le_ncard t).trans_eq (d.normal j).center) (fun t ↦ by omega)
  have no : ¬ P.W i ⊆ B := by
    intro w
    by_cases u : b = j
    · subst b
      obtain ⟨x,m⟩ := (ncard_pos (toFinite _)).mp (show 0 < ((D j).W i).ncard by
        rw [(d.normal j).wing]; omega)
      rcases w m with r|r
      · exact ((D j).central i r).2 m
      exact disjoint_left.mp (d.apart e) ((D j).sub i m) (sub r)
    have q : P.W i ⊆ E := by
      intro x m
      rcases w m with r|r
      · exact False.elim (disjoint_left.mp (d.apart u) (P.sub _ m) (c r))
      exact r
    have n := ncard_le_ncard q
    rw [size,(d.normal b).wing] at n; omega
  have top : ¬ P.T (!i) ⊆ B := by
    intro t
    have n := (ncard_le_ncard (subset_inter t sdiff_subset)).trans small
    rw [(d.normal b).length] at n; omega
  have r : ¬ P.Residue i B := by
    intro t
    have n := (Pair.residue_iff (K := fun _ ↦ k) (d.normal b).rule i B).mp t
    have le := (ncard_le_ncard (inter_subset_inter (Subset.refl B)
      (show P.T i ⊆ P.M from sdiff_subset))).trans small
    rw [(d.normal b).length] at n
    unfold P at *; omega
  change P.grade (F b) i B = 0
  rw [Pair.grade,ite_eq_right top,ite_eq_right r,ite_eq_right (fun t ↦ no t.1)]

end FairMany.Reserve
