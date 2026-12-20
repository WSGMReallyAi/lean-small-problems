module

public import LeanSmallProblems.FairOrdinaryBound

/-! Private and total sizes of pairs in a Pareto comparison. -/
@[expose] public section
namespace FairMany.PairBlock
open Set

variable {G : Type*} {k : ℕ} (P : PairBlock G k) {A B X Y : Set G} {i : Bool}

noncomputable def localSize (A : Set G) := (A ∩ P.M).ncard

lemma level_le (h : P.score i A ≤ P.score i X) : P.level i A ≤ P.level i X :=
  le_of_not_gt fun t ↦ (P.gain i t).not_ge h

lemma sizes (h : P.score i A ≤ P.score i X) (e : P.level i A = P.level i X) :
    P.localSize A ≤ P.localSize X ∧
      (P.localSize A = P.localSize X → A.ncard ≤ X.ncard) := by
  unfold score at h
  rw [e] at h
  rcases Prod.Lex.toLex_le_toLex.mp h with t|⟨_,t⟩
  · exact False.elim ((lt_irrefl _) t)
  rcases Prod.Lex.toLex_le_toLex.mp t with t|⟨r,s⟩
  · exact ⟨t.le,fun eq ↦ False.elim (t.ne eq)⟩
  exact ⟨r.le,fun _ ↦ s⟩

lemma level_three (a : P.level i A = 3) : insert P.z (P.W i) ⊆ A := by
  by_contra t
  have := P.below_token i (A := A) (by omega) t
  omega

lemma level_four (a : P.level i A = 4) : 2*k+2 ≤ P.count i A :=
  le_of_not_gt fun t ↦ (P.below_high i (A := A) (by omega) t).ne a

lemma level_five (a : 5 ≤ P.level i A) : P.T (!i) ⊆ A :=
  by_contra fun t ↦ a.not_gt (P.below_top i t)

variable [Finite G]

lemma token_cost (z : P.z ∈ A) : P.localSize A < A.ncard := by
  exact ncard_lt_ncard ⟨inter_subset_left,fun h ↦ P.outside (h z).2⟩

lemma local_le (A : Set G) : P.localSize A ≤ A.ncard := ncard_inter_le_ncard_left _ _

lemma private_cap (d : Disjoint A B) : P.localSize A + P.localSize B ≤ 4*k+3 := by
  rw [← P.size]
  unfold localSize
  rw [← ncard_union_eq (d.mono inter_subset_left inter_subset_left)]
  exact ncard_le_ncard (union_subset inter_subset_right inter_subset_right)

lemma count_le_local (i : Bool) (A : Set G) : P.count i A ≤ P.localSize A :=
  ncard_le_ncard (inter_subset_inter Subset.rfl (show P.T i ⊆ P.M from sdiff_subset))

omit [Finite G] in
lemma count_zero (d : Disjoint A B) (t : P.T i ⊆ A) : P.count i B = 0 := by
  have : B ∩ P.T i = ∅ :=
    eq_empty_of_forall_notMem fun _ b ↦ disjoint_left.mp d (t b.2) b.1
  rw [count,this,ncard_empty]

lemma no_top (d : Disjoint A B) (t : P.T i ⊆ A) : P.level i B < 4 := by
  have small := P.count_zero d t
  apply P.below_high i _ (by omega)
  apply P.below_top i
  intro h
  have a := ncard_le_ncard (show P.T i ⊆ A ∩ P.M from fun _ x ↦ ⟨t x,x.1⟩)
  have b := ncard_le_ncard (show P.T (!i) ⊆ B ∩ P.M from fun _ x ↦ ⟨h x,x.1⟩)
  rw [P.t_size] at a b
  have c := P.private_cap d
  unfold localSize at c
  omega

/-- An agent at level 4 or higher and a partner at level 1 or higher
consume the entire private supply. If the partner also reaches level 2,
the only alternative to the balanced sizes needs the common good. -/
lemma high_cost (d : Disjoint A B) (a : 4 ≤ P.level true A) (b : 1 ≤ P.level false B) :
    4*k+3 ≤ A.ncard + B.ncard ∧
    (2 ≤ P.level false B →
      (P.z ∈ B ∧ 4*k+4 ≤ A.ncard + B.ncard) ∨
      (P.level true A = 4 ∧ P.level false B = 2 ∧
        P.localSize A = 2*k+2 ∧ P.localSize B = 2*k+1)) := by
  have la := P.local_le A
  have lb := P.local_le B
  have cap := P.private_cap d
  by_cases top : 5 ≤ P.level true A
  · have t : P.T false ⊆ A := P.level_five top
    have small := P.count_zero d t
    have below := P.no_top d t
    have w : P.W false ⊆ B := (P.reach_base false below b).resolve_right
      fun h ↦ by have := h.2; omega
    have l : (P.T false).ncard ≤ P.localSize A := ncard_le_ncard fun _ x ↦ ⟨t x,x.1⟩
    have r : (P.W false).ncard ≤ P.localSize B :=
      ncard_le_ncard fun _ x ↦ ⟨w x,P.sub _ x⟩
    rw [P.t_size] at l
    rw [P.small] at r
    refine ⟨by omega, fun m ↦ .inl ?_⟩
    have high : P.level false B = 3 := by
      by_contra ne
      have := (P.reach_middle false (A := B) (by omega) m).1.2
      omega
    have z := P.level_three high (mem_insert _ _)
    have := P.token_cost z
    exact ⟨z,by omega⟩
  have eq : P.level true A = 4 := by omega
  have big := P.level_four eq
  have bt : P.level false B < 5 := P.below_top false (fun h ↦ a.not_gt (P.no_top d.symm h))
  have c := (P.capacity true d).trans (ncard_inter_le_ncard_left _ _)
  rw [P.size] at c
  change P.count true A + P.count false B ≤ 4*k+3 at c
  have low := P.below_high false bt (by omega)
  have mid : P.Middle false B := by
    apply (P.reach_base false low b).resolve_left
    intro w
    have t : P.count true A ≤ 2*k+1 := P.other false w d.symm
    omega
  have l := big.trans (P.count_le_local true A)
  have r := mid.2.trans (P.count_le_local false B)
  have no : ¬ insert P.z (P.W false) ⊆ B := by
    intro w
    have t : P.count true A ≤ 2*k+1 := P.other false (insert_subset_iff.mp w).2 d.symm
    omega
  have := P.below_token false low no
  exact ⟨by omega,fun _ ↦ .inr (by exact ⟨eq,by omega,by omega,by omega⟩)⟩


structure Source (A B : Set G) : Prop where
  left : P.level true A = 3
  right : P.level false B = 1
  token : A.ncard = P.localSize A + 1
  own : B.ncard = P.localSize B
  size : A.ncard + B.ncard ≤ 4*k+2

structure Regular (A B : Set G) : Prop where
  left : P.level true A = 4
  right : P.level false B = 2
  high : P.localSize A = 2*k+2
  mid : P.localSize B = 2*k+1

def Same (A B X Y : Set G) : Prop :=
  P.score true X = P.score true A ∧ P.score false Y = P.score false B

omit [Finite G] in
lemma same_score (a : P.level i A = P.level i X) (c : P.localSize A = P.localSize X)
    (s : A.ncard = X.ncard) : P.score i X = P.score i A := by
  unfold localSize at c
  unfold score
  rw [a,c,s]

lemma source_cost (s : P.Source A B) (d : Disjoint X Y)
    (a : P.score true A ≤ P.score true X) (b : P.score false B ≤ P.score false Y) :
    A.ncard + B.ncard ≤ X.ncard + Y.ncard ∧
      (A.ncard + B.ncard = X.ncard + Y.ncard → P.z ∈ X ∧ P.Same A B X Y) := by
  have l := s.left.ge.trans (P.level_le a)
  have r := s.right.ge.trans (P.level_le b)
  have old := s.size
  by_cases t : 4 ≤ P.level true X
  · have := (P.high_cost d t r).1
    omega
  have e : P.level true X = 3 := by omega
  obtain ⟨z,w⟩ := insert_subset_iff.mp (P.level_three e)
  by_cases top : 5 ≤ P.level false Y
  · have top' : P.T true ⊆ Y := P.level_five top
    have big : (P.T true).ncard ≤ Y.ncard := ncard_le_ncard top'
    have m : (P.W true).ncard ≤ X.ncard := ncard_le_ncard w
    rw [P.t_size] at big
    rw [P.small] at m
    omega
  have f : P.level false Y = 1 := by
    have h : P.count false Y ≤ 2*k+1 := P.other true w d
    have lt : P.level false Y < 5 := by omega
    have small := P.below_token false (P.below_high false lt (by omega))
      (fun q ↦ disjoint_left.mp d z (q (mem_insert _ _)))
    by_contra ne
    have mid := (P.reach_middle false small (by omega)).1
    obtain ⟨x,xw⟩ := (ncard_pos (toFinite (P.W true))).mp (by rw [P.small]; omega)
    exact disjoint_left.mp d (w xw) (mid.1 xw)
  have el := s.left.trans e.symm
  have er := s.right.trans f.symm
  have cl := (P.sizes a el).1
  have cr := (P.sizes b er).1
  have := P.token_cost z
  have := P.local_le Y
  have := s.token
  have := s.own
  exact ⟨by omega,fun _ ↦ ⟨z,P.same_score el (by omega) (by omega),
    P.same_score er (by omega) (by omega)⟩⟩

lemma source_no_token (s : P.Source A B) (d : Disjoint X Y)
    (a : P.score true A ≤ P.score true X) (b : P.score false B ≤ P.score false Y)
    (no : P.z ∉ X) : 4*k+3 ≤ X.ncard + Y.ncard := by
  have l := s.left.ge.trans (P.level_le a)
  have r := s.right.ge.trans (P.level_le b)
  have h : 4 ≤ P.level true X := by
    by_contra! low
    exact no (P.level_three (by omega : P.level true X = 3) (mem_insert _ _))
  exact (P.high_cost d h r).1

lemma regular_cost (s : P.Regular A B) (d : Disjoint X Y)
    (a : P.score true A ≤ P.score true X) (b : P.score false B ≤ P.score false Y) :
    (P.z ∈ Y ∧ 4*k+4 ≤ X.ncard + Y.ncard) ∨
      (A.ncard + B.ncard ≤ X.ncard + Y.ncard ∧
        (A.ncard + B.ncard = X.ncard + Y.ncard → P.Same A B X Y)) := by
  have l := s.left.ge.trans (P.level_le a)
  have r := s.right.ge.trans (P.level_le b)
  rcases (P.high_cost d l (by omega)).2 r with ⟨z,c⟩|⟨e,f,g,h⟩
  · exact .inl ⟨z,c⟩
  right
  have el := s.left.trans e.symm
  have er := s.right.trans f.symm
  have cl := s.high.trans g.symm
  have cr := s.mid.trans h.symm
  have := (P.sizes a el).2 cl
  have := (P.sizes b er).2 cr
  exact ⟨by omega,fun _ ↦ ⟨P.same_score el cl (by omega),P.same_score er cr (by omega)⟩⟩

end FairMany.PairBlock
