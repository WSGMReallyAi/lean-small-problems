module

public import LeanSmallProblems.FairFlowBounds

/-! The cost of a weak improvement for any additional source. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k : ℕ} (P : PairBlock G k) {A B X Y : Set G} {i : Bool}

/-- A reduction in size or a strict gain at unchanged size needs the
common good and costs more than the two groups can jointly afford. -/
def Guard (m : ℕ) (A B : Set G) : Prop :=
  ∀ ⦃X Y⦄, Disjoint X Y → P.score true A ≤ P.score true X → P.score false B ≤ P.score false Y →
    ((P.z ∈ X ∨ P.z ∈ Y) ∧ m + (A.ncard + B.ncard) < 4 * k + 3 + (X.ncard + Y.ncard)) ∨
    (A.ncard + B.ncard ≤ X.ncard + Y.ncard ∧
      (A.ncard + B.ncard = X.ncard + Y.ncard → P.Same A B X Y))

variable [Finite G]

lemma cheap_min (i : Bool) (p : 1 ≤ P.level i X) : k + 1 ≤ X.ncard := by
  by_cases h : 5 ≤ P.level i X
  · have := ncard_le_ncard (P.level_five h)
    rw [P.t_size] at this
    omega
  have cap := (P.count_le_local i X).trans (P.local_le X)
  by_cases t : 4 ≤ P.level i X
  · have := P.level_four (by omega : P.level i X = 4)
    omega
  rcases P.reach_base i (by omega : P.level i X < 4) p with w|m
  · simpa [P.small] using ncard_le_ncard w
  have := m.2
  omega

lemma cheap_low (i : Bool) (d : Disjoint X Y) (s : X.ncard + Y.ncard ≤ 4 * k + 2)
    (p : 1 ≤ P.level i X) (q : 1 ≤ P.level (!i) Y) : P.level i X < 4 := by
  have a := P.cheap_min i p
  have b := P.cheap_min (!i) q
  have miss : ¬ P.M ⊆ X ∪ Y := by
    intro h
    have := ncard_le_ncard h
    rw [P.size,ncard_union_eq d] at this
    omega
  apply P.missing_low i d miss _ _ q <;> apply P.below_top <;> intro h <;>
    have t := ncard_le_ncard h <;> rw [P.t_size] at t <;> omega

lemma cheap_cases (i : Bool) (d : Disjoint X Y) (s : X.ncard + Y.ncard ≤ 4 * k + 2)
    (p : 2 ≤ P.level i X) (q : 1 ≤ P.level (!i) Y) :
    (P.z ∈ X ∧ k + 2 ≤ X.ncard ∧ P.level (!i) Y = 1) ∨
    (4 * k + 2 ≤ X.ncard + Y.ncard ∧ P.level i X = 2 ∧ P.level (!i) Y = 2) := by
  have a := P.cheap_low i d s (by omega) q
  have b := P.cheap_low (!i) d.symm (by omega) q (by rw [Bool.not_not]; omega)
  by_cases t : P.level i X = 3
  · obtain ⟨z,w⟩ := insert_subset_iff.mp (P.level_three t)
    have l := ncard_le_ncard (P.level_three t)
    rw [ncard_insert_of_notMem (fun h ↦ P.outside (P.sub i h)),P.small] at l
    have e := P.below_token (!i) b (fun u ↦ disjoint_left.mp d z (u (mem_insert _ _)))
    refine .inl ⟨z,l,?_⟩
    by_contra ne
    have v := (P.reach_middle (!i) e (by omega)).1.1
    rw [Bool.not_not] at v
    exact P.wing_absent d w v
  have m := (P.reach_middle i (A := X) (by omega) p).1
  have n := (P.reach_base (!i) b q).resolve_left (P.wing_absent d m.1)
  have v := (P.count_le_local i X).trans (P.local_le X)
  have w := (P.count_le_local (!i) Y).trans (P.local_le Y)
  have := m.2
  have := n.2
  have := P.below_token (!i) b (fun u ↦ P.wing_absent d m.1 ((subset_insert _ _).trans u))
  have := P.middle (!i) n
  exact .inr ⟨by omega,by omega,by omega⟩

lemma steady (a : A ⊆ P.M) (p : P.score i A ≤ P.score i X) (e : P.level i A = P.level i X) :
    A.ncard ≤ X.ncard ∧ (A.ncard = X.ncard → P.score i X = P.score i A) := by
  have h := (P.sizes p e).1
  have t := P.local_le X
  have eq : P.localSize A = A.ncard := congrArg _ (inter_eq_self_of_subset_left a)
  exact ⟨by omega,fun n ↦ P.same_score e (by omega) n⟩

lemma light_guard {m : ℕ} (a : A ⊆ P.M) (b : B ⊆ P.M)
    (l : P.level true A = 1) (r : P.level false B = 1)
    (u : A.ncard + B.ncard ≤ 4 * k + 1)
    (c : m + A.ncard ≤ 5 * k + 4) (e : m + B.ncard ≤ 5 * k + 4) : P.Guard m A B := by
  intro X Y d p q
  by_cases s : A.ncard + B.ncard < X.ncard + Y.ncard
  · exact .inr ⟨s.le,fun t ↦ False.elim (s.ne t)⟩
  have x := P.level_le p
  have y := P.level_le q
  by_cases h : 2 ≤ P.level true X
  · rcases P.cheap_cases true d (by omega) h (by exact r.ge.trans y) with ⟨z,t,f⟩|⟨t,_⟩
    · have := (P.steady b q (r.trans f.symm)).1
      exact .inl ⟨.inl z,by omega⟩
    omega
  by_cases j : 2 ≤ P.level false Y
  · rcases P.cheap_cases false d.symm (by omega) j (by exact l.ge.trans x) with ⟨z,t,f⟩|⟨t,_⟩
    · have := (P.steady a p (l.trans f.symm)).1
      exact .inl ⟨.inr z,by omega⟩
    omega
  obtain ⟨cx,sx⟩ := P.steady a p (by omega)
  obtain ⟨cy,sy⟩ := P.steady b q (by omega)
  exact .inr ⟨by omega,fun _ ↦ ⟨sx (by omega),sy (by omega)⟩⟩

lemma mid_guard (m : ℕ) (a : A ⊆ P.M) (b : B ⊆ P.M)
    (l : P.level true A = 2) (r : P.level false B = 2)
    (u : A.ncard + B.ncard = 4 * k + 2) : P.Guard m A B := by
  intro X Y d p q
  by_cases s : A.ncard + B.ncard < X.ncard + Y.ncard
  · exact .inr ⟨s.le,fun t ↦ False.elim (s.ne t)⟩
  have x := P.level_le p
  have y := P.level_le q
  rcases P.cheap_cases true d (by omega) (l.ge.trans x)
    ((by decide : 1 ≤ 2).trans (r.ge.trans y)) with ⟨_,_,t⟩|⟨_,t,f⟩
  · change P.level false Y = 1 at t
    omega
  obtain ⟨cx,sx⟩ := P.steady a p (l.trans t.symm)
  obtain ⟨cy,sy⟩ := P.steady b q (r.trans f.symm)
  exact .inr ⟨by omega,fun _ ↦ ⟨sx (by omega),sy (by omega)⟩⟩

end FairMany.PairBlock
