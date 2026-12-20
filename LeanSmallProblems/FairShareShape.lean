module

public import LeanSmallProblems.FairSharePO

/-! Sufficient bundle shapes for exact envy-freeness within and across pairs. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} [Finite G] {k : ℕ} (P : PairBlock G k) {A B : Set G}

lemma wing_absent {i : Bool} (d : Disjoint A B) (w : P.W i ⊆ A) : ¬ P.W i ⊆ B := by
  obtain ⟨x,h⟩ := (ncard_pos (toFinite (P.W i))).mp (by rw [P.small]; omega)
  exact fun b ↦ disjoint_left.mp d (w h) (b h)

lemma level_small (hk : 0 < k) (i : Bool) (s : P.localSize A ≤ 2 * k + 2) :
    P.level i A < 5 := by
  apply P.below_top i
  intro t
  have b : (P.T (!i)).ncard ≤ P.localSize A := ncard_le_ncard fun _ x ↦ ⟨t x,x.1⟩
  rw [P.t_size] at b
  omega

lemma level_low (hk : 0 < k) (i : Bool) (s : P.localSize A ≤ 2 * k + 1) :
    P.level i A < 4 := by
  have := P.count_le_local i A
  exact P.below_high i (P.level_small hk i (by omega : P.localSize A ≤ 2 * k + 2)) (by omega)

lemma value_zero (hk : 0 < k) (i : Bool) (s : P.localSize A ≤ 2 * k)
    (w : ¬ P.W i ⊆ A) : P.level i A < 1 := by
  by_contra! b
  have h := (P.reach_base i
    (P.level_low hk i (by omega : P.localSize A ≤ 2 * k + 1)) b).resolve_left w
  have := h.2
  have := P.count_le_local i A
  omega

def Peace (A B : Set G) :=
  1 ≤ P.level true A ∧ 1 ≤ P.level false B ∧
    P.level true B < P.level true A ∧ P.level false A < P.level false B

lemma source_shape (hk : 0 < k) (d : Disjoint A B) (w : P.W true ⊆ A) (v : P.W false ⊆ B)
    (z : P.z ∈ A) (u : P.localSize A ≤ 2 * k) (t : P.localSize B ≤ 2 * k + 1)
    (a : A.ncard = P.localSize A + 1) (b : B.ncard = P.localSize B) :
    P.Source A B ∧ P.Peace A B := by
  have l := P.token true (insert_subset_iff.mpr ⟨z,w⟩)
  have r := P.base false v
  have c := P.level_low hk true (A := A) (by omega)
  have e := P.below_token false (P.level_low hk false t)
    (fun h ↦ disjoint_left.mp d z (h (mem_insert _ _)))
  have m : P.level false B < 2 := by
    by_contra! g
    exact P.wing_absent d w (P.reach_middle false e g).1.1
  have x := P.below_token true (P.level_low hk true t)
    (fun h ↦ disjoint_left.mp d z (h (mem_insert _ _)))
  have y := P.value_zero hk false u (P.wing_absent d.symm v)
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,
    by unfold Peace; omega⟩

lemma regular_shape (hk : 0 < k) (d : Disjoint A B)
    (w : P.W false ⊆ A) (v : P.W true ⊆ B) (no : P.z ∉ A) (z : P.z ∉ B)
    (u : P.localSize A = 2 * k + 2) (t : P.localSize B = 2 * k + 1) :
    P.Regular A B ∧ P.Peace A B := by
  have l : 4 ≤ P.level true A := by
    apply P.high
    exact u.ge.trans (ncard_le_ncard fun _ x ↦
      ⟨x.1,x.2,fun h ↦ disjoint_left.mp d x.1 (v h)⟩)
  have r : 2 ≤ P.level false B := by
    apply P.middle
    exact ⟨v,t.ge.trans (ncard_le_ncard fun _ x ↦
      ⟨x.1,x.2,fun h ↦ disjoint_left.mp d (w h) x.1⟩)⟩
  have c := P.level_small hk true u.le
  have e := P.below_token false (P.level_low hk false t.le)
    (fun h ↦ z (h (mem_insert _ _)))
  have x := P.level_low hk true t.le
  have y : P.level false A < 2 := by
    have small : P.count false A < 2 * k + 2 := by
      have sub : P.W false ⊆ A ∩ P.M := fun _ h ↦ ⟨w h,P.sub _ h⟩
      have h := ncard_sdiff_add_ncard_of_subset sub
      rw [P.small,← localSize] at h
      have q : P.count false A ≤ ((A ∩ P.M) \ P.W false).ncard :=
        ncard_le_ncard fun _ g ↦ ⟨⟨g.1,g.2.1⟩,g.2.2⟩
      omega
    have h := P.below_high false (P.level_small hk false u.le) small
    have low := P.below_token false h (fun s ↦ no (s (mem_insert _ _)))
    by_contra! high
    exact P.wing_absent d.symm v (P.reach_middle false low high).1.1
  exact ⟨⟨by omega,by omega,u,t⟩,by unfold Peace; omega⟩

end FairMany.PairBlock
