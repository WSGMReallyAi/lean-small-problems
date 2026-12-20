module

public import LeanSmallProblems.FairFlowBudget

/-! One common deletion per bundle. The second construction permits
a level-zero partner, protected by the size of the retained private stock. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k l : ℕ} (P : PairBlock G k) {A B S : Set G} {i : Bool}

def Protected (i : Bool) (S A : Set G) : Prop :=
  1 ≤ P.level i A ∨ (P.M \ S).ncard < P.localSize A

def Trim (l : ℕ) (i : Bool) (A B : Set G) : Prop :=
  ∃ E ⊆ B, E.ncard ≤ l ∧ P.score i (B \ E) ≤ P.score i A

def Calm (l : ℕ) (S A B : Set G) : Prop :=
  P.Protected true S A ∧ P.Protected false S B ∧ P.Trim l true A B ∧ P.Trim l false B A

lemma no_trim (h : P.score i B ≤ P.score i A) : P.Trim l i A B :=
  ⟨∅,empty_subset _,by simp,by simpa using h⟩

lemma Peace.calm {P : PairBlock G k} (h : P.Peace A B) : P.Calm l S A B :=
  ⟨.inl h.1,.inl h.2.1,P.no_trim (P.gain true h.2.2.1).le,
    P.no_trim (P.gain false h.2.2.2).le⟩

variable [Finite G]

lemma high_guard (m : ℕ) (hk : 0 < k) (a : A ⊆ P.M) (b : B ⊆ P.M)
    (h : A.ncard = 2 * k + 2) (s : A.ncard + B.ncard ≤ 4 * k + 1)
    (l : P.level true A = 4) (r : P.level false B = 0) : P.Guard m A B := by
  intro X Y d p q
  by_cases t : A.ncard + B.ncard < X.ncard + Y.ncard
  · exact .inr ⟨t.le,fun e ↦ False.elim (t.ne e)⟩
  have x := l.ge.trans (P.level_le p)
  have low : P.level false Y = 0 := by
    by_contra ne
    have := (P.high_cost d x (by omega)).1
    omega
  obtain ⟨cy,sy⟩ := P.steady b q (r.trans low.symm)
  have := P.local_le X
  have := P.level_small hk true (A := X) (by omega)
  obtain ⟨cx,sx⟩ := P.steady a p (by omega)
  exact .inr ⟨by omega,fun _ ↦ ⟨sx (by omega),sy (by omega)⟩⟩

lemma equal_trim (hk : 0 < k) (a : A ⊆ P.M) (b : B ⊆ P.M) (w : P.W i ⊆ A)
    (small : B.ncard ≤ 2 * k) (lt : B.ncard < A.ncard) (size : A.ncard ≤ B.ncard + l) :
    P.Trim l i B A := by
  obtain ⟨x,t⟩ := (ncard_pos (toFinite (P.W i))).mp (by rw [P.small]; omega)
  obtain ⟨L,sub,c⟩ := exists_subset_card_eq (s := A \ {x}) (n := B.ncard)
    (by rw [ncard_sdiff_singleton_of_mem (w t)]; omega)
  have sl : L ⊆ A := sub.trans sdiff_subset
  have no : ¬ P.W i ⊆ L := fun h ↦ (sub (h t)).2 rfl
  have zero := P.value_zero hk i (A := L) ((P.local_le L).trans (by omega)) no
  have eq : A \ (A \ L) = L := by rw [sdiff_sdiff_right_self,inter_eq_self_of_subset_right sl]
  refine ⟨A \ L,sdiff_subset,by have := ncard_sdiff_add_ncard_of_subset sl; omega,?_⟩
  rw [eq]
  rcases (show P.level i L ≤ P.level i B by omega).eq_or_lt with e|e
  · exact (P.same_score e (by rw [localSize,localSize,inter_eq_self_of_subset_left (sl.trans a),
      inter_eq_self_of_subset_left b,c]) c).ge
  exact (P.gain i e).le

lemma high_plan (hk : 0 < k) (hl : l ≤ k) (m : ℕ) (sub : S ⊆ P.M)
    (w : ∀ i, P.W i ⊆ S) (small : S.ncard ≤ 4 * k + 1) (room : 4 * k + 4 ≤ S.ncard + l) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ P.Calm l S A B ∧ P.Guard m A B := by
  obtain ⟨A,B,d,eq,x,y,n⟩ := P.wings_split false w (n := 2 * k + 2) (by omega) (by omega)
  have a : A ⊆ P.M := subset_union_left.trans (eq.subset.trans sub)
  have b : B ⊆ P.M := subset_union_right.trans (eq.subset.trans sub)
  have tot : A.ncard + B.ncard = S.ncard := by rw [← ncard_union_eq d,eq]
  have h : A ⊆ P.T true := fun _ t ↦ ⟨a t,fun e ↦ disjoint_left.mp d t (y e)⟩
  have hi := P.high true (A := A) (by rw [count,inter_eq_self_of_subset_left h,n])
  have := P.level_small hk true ((P.local_le A).trans_eq n)
  have z := P.value_zero hk false (A := B) ((P.local_le B).trans (by omega))
    (P.wing_absent d x)
  have cross := P.level_low hk true (A := B) ((P.local_le B).trans (by omega))
  have s := ncard_sdiff_add_ncard_of_subset sub
  rw [P.size] at s
  refine ⟨A,B,d,eq,⟨.inl (by omega),.inr ?_,P.no_trim (P.gain true
    (cross.trans_le hi)).le,P.equal_trim hk a b x (by omega) (by omega) (by omega)⟩,
    P.high_guard m hk a b n (by omega) (by omega) (by omega)⟩
  rw [localSize,inter_eq_self_of_subset_left b]
  omega

end FairMany.PairBlock
