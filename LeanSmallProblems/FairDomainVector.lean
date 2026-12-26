module

public import LeanSmallProblems.FairDomainExchange

/-! Actual utilities provide local tests even for common deletion and
actual envy. Fix one attained vector across all comparisons, then apply
a single common Hall choice and the separate Pareto cuts. -/
@[expose] public section
namespace FairMany.Domain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W P Q : I → Set G} {i j q : I} {S T D E J U : Set I}
  {Z A B : Set G} {C K : I → Set G → Prop} {d : I → ℕ} {s t h r b k : ℕ}

variable {V : I → Set G} {N : I → ℕ} {O : I → Set I}

/-- V represents the actual utility vector, not a lower bound.
C can prescribe extra requirements on each individual package. -/
def compareAt (u : I → Set G → R) (V : I → Set G) (C : I → Set G → Prop)
    (N : I → ℕ) (O : I → Set I) (j : I) (B : Set G) :=
  u j B = u j (V j) ∧ C j B ∧ ∃ A ⊆ B, A.ncard ≤ N j ∧
    ∀ i ∈ O j, u i (B \ A) ≤ u i (V i)

def respects (u : I → Set G → R) (X : I → Set G) (N : I → ℕ) (O : I → Set I) :=
  ∀ j, ∃ A ⊆ X j, A.ncard ≤ N j ∧ ∀ i ∈ O j, u i (X j \ A) ≤ u i (X i)

def same (u : I → Set G → R) (V X : I → Set G) :=
  ∀ i, u i (X i) = u i (V i)

def Frontier (u : I → Set G → R) (V : I → Set G) :=
  ∀ i, ¬ Can u V univ {i} ∅ 0

def challenged (u : I → Set G → R) (X : I → Set G) (N : I → ℕ) (E : I → Set I)
    (q : I) (A : Set G) :=
  ∃ j ∈ E q, Scale.Claim u X (N j) q j A

def replaceFrom (u : I → Set G → R) (X : I → Set G) (N : I → ℕ)
    (E : I → Set I) (D : Set I) (q : I) (A : Set G) :=
  q ∈ D → challenged u X N E q A

lemma compare_iff :
    (∀ i, compareAt u V C N O i (X i)) ↔ same u V X ∧
      (∀ i, C i (X i)) ∧ respects u X N O := by
  constructor
  · intro p
    refine ⟨fun i ↦ (p i).1,fun i ↦ (p i).2.1,fun j ↦ ?_⟩
    obtain ⟨A,d,b,t⟩ := (p j).2.2
    exact ⟨A,d,b,fun i v ↦ (t i v).trans_eq (p i).1.symm⟩
  rintro ⟨e,w,b⟩ j
  obtain ⟨A,d,t,g⟩ := b j
  exact ⟨e j,w j,A,d,t,fun i v ↦ (g i v).trans_eq (e i)⟩

lemma same.actual (p : same u V X) (A : Set G) :
    {i | u i (X i) < u i A} = {i | u i (V i) < u i A} := by
  ext i
  change u i (X i) < u i A ↔ _
  rw [p i]
  rfl

lemma frontier_iff (p : same u V X) : Frontier u V ↔ Efficient u X := by
  constructor
  · intro t Y y m i
    apply le_of_not_gt
    intro e
    exact t i (all_can.mpr ⟨Y,y,fun j ↦ (p j).symm.le.trans (m j),
      by rintro l (rfl : l = i); exact (p _).symm.trans_lt e⟩)
  intro a i n
  obtain ⟨Y,y,m,b⟩ := all_can.mp n
  exact (b i rfl).not_ge ((a Y y (fun j ↦ (p j).le.trans (m j)) i).trans_eq (p i))

lemma respects_iff :
    respects u X N (fun _ ↦ univ) ↔ BudgetEF N u X := by
  simp [respects,BudgetEF,Safe]

lemma common_iff :
    respects u X (fun _ ↦ k) (fun _ ↦ univ) ↔ UniformEF k u X :=
  respects_iff

lemma replace_gain (g : ∀ i, replaceFrom u X N O D i (Y i)) :
    Improves u X Y D := by
  intro i d
  obtain ⟨_,_,t⟩ := g i d
  exact t.want

variable [Finite G]

lemma part_iff : Partitioned X ↔ Feasible X ∧ (Free X).ncard = 0 := by
  rw [ncard_eq_zero (by toFinite_tac)]
  simp [Partitioned,Free,Set.eq_empty_iff_forall_notMem]

omit [Finite G] in
/-- Exact comparison and envy constraints under the same floors and
the same joint counts. V, unlike X, may have intersecting representatives. -/
theorem actual_iff :
    (∃ X, Witness (pay u F S) Z X ∧ (∀ i, C i (X i)) ∧ respects u X N O ∧
      (gains u F (S ∩ D) X).ncard = h ∧ (Free X).ncard = s) ↔
    ∃ V, Joint u F (compareAt u V C N O) S D Z h s := by
  constructor
  · rintro ⟨X,x,c,g,w,f⟩
    exact ⟨X,X,x,compare_iff.mpr ⟨fun _ ↦ rfl,c,g⟩,w,f⟩
  rintro ⟨_,X,x,c,w,f⟩
  obtain ⟨_,e,d⟩ := compare_iff.mp c
  exact ⟨X,x,e,d,w,f⟩

variable [Fintype I]

theorem frontier_cuts :
    Frontier u V ↔ ∀ i d P, Menu (ask u V (any I G) univ {i}) ∅ P d →
      (∑ j, d j) ≤ Nat.card G →
      ∃ B : Finset I, (Access.area P B).ncard < ∑ j ∈ B, d j := by
  simp only [Frontier,Can,cut_iff,Nat.add_zero]

theorem solve_iff :
    (∃ X, Partitioned X ∧ Efficient u X ∧ (∀ i, C i (X i)) ∧ respects u X N O) ↔
      ∃ V d P, Frontier u V ∧ Menu (compareAt u V C N O) ∅ P d ∧
        (∑ i, d i) = Nat.card G ∧ Access.Hall P d := by
  constructor
  · rintro ⟨X,x,a,c,g⟩
    have f : Exact (compareAt u X C N O) ∅ 0 :=
      ⟨X,⟨x.1,empty_subset _,compare_iff.mpr ⟨fun _ ↦ rfl,c,g⟩⟩,(part_iff.mp x).2⟩
    obtain ⟨d,P,b,e,w⟩ := exact_iff.mp f
    exact ⟨X,d,P,(frontier_iff (V := X) (fun _ ↦ rfl)).mpr a,b,e,w⟩
  rintro ⟨V,d,P,q,b,e,w⟩
  obtain ⟨X,⟨x,_,f⟩,g⟩ := exact_iff.mpr
    (show ∃ d P, Menu (compareAt u V C N O) ∅ P d ∧ (∑ i, d i) + 0 = Nat.card G ∧
      Access.Hall P d from ⟨d,P,b,e,w⟩)
  obtain ⟨t,a,c⟩ := compare_iff.mp f
  exact ⟨X,part_iff.mpr ⟨x,g⟩,(frontier_iff t).mp q,a,c⟩

theorem original_iff :
    Ceiling.Solution u k ↔ ∃ V d P, Frontier u V ∧
      Menu (compareAt u V (any I G) (fun _ ↦ k) (fun _ ↦ univ)) ∅ P d ∧
      (∑ i, d i) = Nat.card G ∧ Access.Hall P d := by
  rw [← solve_iff]
  simp only [Ceiling.Solution,any,implies_true,true_and,common_iff]

end FairMany.Domain
