module

public import LeanSmallProblems.FairPoolSplit

/-! Any prescribed allocation of the common supply that activates both
members of each recipient pair can be extended to uniform EF1 and PO. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}

structure Shares (C : Set G) (E : I × Bool → Set G) : Prop where
  unique : Feasible E
  inside : ∀ i, E i ⊆ C
  cover : ∀ x ∈ C, ∃ i, x ∈ E i

def Together (E : I × Bool → Set G) : Prop :=
  ∀ g, (E (g, true)).Nonempty ↔ (E (g, false)).Nonempty

def Kept (D : I → PairBlock G k) (C : Set G) (E X : I × Bool → Set G) : Prop :=
  (∀ g, (D g).M ⊆ X (g, true) ∪ X (g, false)) ∧ ∀ i, X i ∩ C = E i

variable {E : I × Bool → Set G}

lemma Shares.partition (s : Supply D C) (e : Shares C E) :
    Partitioned (fun g ↦ (D g).M ∪ (E (g, true) ∪ E (g, false))) := by
  have out (g) : E (g, true) ∪ E (g, false) ⊆ C := union_subset (e.inside _) (e.inside _)
  constructor
  · intro g j x a b
    by_contra ne
    rcases a with a|a <;> rcases b with b|b
    · exact disjoint_left.mp (s.apart ne) a b
    · exact disjoint_left.mp (s.sep g) a (out j b)
    · exact disjoint_left.mp (s.sep j) b (out g a)
    rcases a with l|l <;> rcases b with r|r <;> exact ne (congrArg Prod.fst (e.unique l r))
  intro x
  rcases s.cover x with t|⟨g,h⟩
  · obtain ⟨⟨g,i⟩,m⟩ := e.cover x t
    cases i
    · exact ⟨g,.inr (.inr m)⟩
    exact ⟨g,.inr (.inl m)⟩
  exact ⟨g,.inl h⟩

variable [Finite G]

lemma Shares.split (s : Supply D C) (e : Shares C E) (both : Together E) (hk : 0 < k)
    (g : I) : ∃ A B, Disjoint A B ∧ A ∪ B = (D g).M ∪ (E (g, true) ∪ E (g, false)) ∧
      A ∩ C = E (g, true) ∧ B ∩ C = E (g, false) ∧
      (D g).Comfortable C A B ∧ (D g).Rigid C A B := by
  by_cases l : (E (g, true)).Nonempty
  · exact (D g).double_split hk (s.mark g) (s.sep g) (e.inside _) (e.inside _)
      (pair_dis e.unique g) l ((both g).mp l)
  rw [not_nonempty_iff_eq_empty.mp l,not_nonempty_iff_eq_empty.mp
    (mt (both g).mpr l),union_empty,union_empty]
  exact (D g).zero_split hk (s.mark g) (s.sep g)

lemma unseen (P : PairBlock G k) (hk : 0 < k) (i : Bool) {B : Set G}
    (h : Disjoint B P.M) : P.rank C i B < 1 := by
  have low : P.localSize (P.view C B) ≤ 2 * k :=
    by rw [localSize,P.view_private,disjoint_iff_inter_eq_empty.mp h,ncard_empty]; omega
  apply P.value_zero hk i low
  intro w
  obtain ⟨x,xw⟩ := (ncard_pos (toFinite (P.W i))).mp (by rw [P.small]; omega)
  exact disjoint_left.mp h (P.from_view (P.sub i) w xw) (P.sub i xw)

def PoolCalm (P : PairBlock G k) (C A B : Set G) (l : ℕ) : Prop :=
  1 ≤ P.rank C true A ∧ 1 ≤ P.rank C false B ∧
  (∃ R ⊆ B, R.ncard ≤ l ∧ P.pooled C true (B \ R) ≤ P.pooled C true A) ∧
  (∃ R ⊆ A, R.ncard ≤ l ∧ P.pooled C false (A \ R) ≤ P.pooled C false B)

omit [Finite G] in
lemma Comfortable.calm {P : PairBlock G k} {A B : Set G} {l : ℕ}
    (h : P.Comfortable C A B) (pos : 1 ≤ l) : P.PoolCalm C A B l := by
  obtain ⟨R,m,t,w⟩ := h.2.2.2
  exact ⟨h.1,h.2.1,⟨∅,empty_subset _,by simp,by simpa using h.2.2.1⟩,R,m,t.trans pos,w⟩

lemma Supply.assemble [Finite I] (s : Supply D C) (e : Shares C E) (hk : 0 < k) {l : ℕ}
    (plan : ∀ g, ∃ A B, Disjoint A B ∧ A ∪ B = (D g).M ∪ (E (g, true) ∪ E (g, false)) ∧
      A ∩ C = E (g, true) ∧ B ∩ C = E (g, false) ∧
      (D g).PoolCalm C A B l ∧ (D g).Rigid C A B) :
    ∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧ Kept D C E X ∧
      UniformEF l (exchangeable D C) X := by
  choose A B dis join left r calm rigid using plan
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  let U g := (D g).M ∪ (E (g, true) ∪ E (g, false))
  have full : Partitioned U := e.partition s
  have sub (g i) : X (g,i) ⊆ U g := by
    unfold U
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have p : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨j,t⟩ x h y
      have eq := full.1 (sub g i h) (sub j t y)
      subst j
      cases i <;> cases t
      · rfl
      · exact False.elim (disjoint_left.mp (dis g) y h)
      · exact False.elim (disjoint_left.mp (dis g) h y)
      rfl
    intro x
    obtain ⟨g,t⟩ := full.2 x
    rw [show U g = A g ∪ B g from (join g).symm] at t
    exact t.elim (fun h ↦ ⟨(g, true),h⟩) (fun h ↦ ⟨(g, false),h⟩)
  refine ⟨X,p,rigid_efficient p rigid,⟨fun g ↦ subset_union_left.trans (join g).symm.subset,
    ?_⟩,?_⟩
  · rintro ⟨g,i⟩
    cases i
    · exact r g
    exact left g
  rintro ⟨g,i⟩
  have localEF : ∃ F ⊆ X (g,i), F.ncard ≤ l ∧
      (D g).pooled C (!i) (X (g,i) \ F) ≤ (D g).pooled C (!i) (X (g,!i)) := by
    cases i
    · exact (calm g).2.2.1
    exact (calm g).2.2.2
  obtain ⟨F,t,n,h⟩ := localEF
  refine ⟨F,t,n,?_⟩
  rintro ⟨j,b⟩
  by_cases same : j = g
  · subst j
    by_cases u : b = i
    · subst b; exact ((D g).pooled_strict (s.mark g) i).monotone sdiff_subset
    rw [show b = !i by simp [Bool.eq_not_iff,u]]
    exact h
  have low := unseen (C := C) (D j) hk b (B := X (g,i) \ F)
    (disjoint_left.mpr (fun _ x y ↦ same (full.1 (.inl y) (sub g i x.1))))
  have high : 1 ≤ (D j).rank C b (X (j,b)) := by
    cases b
    · exact (calm j).2.1
    exact (calm j).1
  exact ((D j).rank_gain (low.trans_le high)).le

theorem Supply.realize [Finite I] (s : Supply D C) (e : Shares C E)
    (both : Together E) (hk : 0 < k) :
    ∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧ Kept D C E X ∧
      UniformEF 1 (exchangeable D C) X := by
  classical
  apply s.assemble e hk
  intro g
  obtain ⟨A,B,d,u,x,y,h,p⟩ := e.split s both hk g
  exact ⟨A,B,d,u,x,y,h.calm le_rfl,p⟩

end FairMany.PairBlock
