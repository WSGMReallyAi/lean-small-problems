module

public import LeanSmallProblems.FairPlateauLock

/-! One family of complete Pareto optima, a common floor vector,
and a nonempty set of binding coordinates on each row. The lock applies
to arbitrary feasible allocations, not just changes in a single bundle. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

structure Board (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (F : I → Set G) (X : I → I → Set G) (a : I → I) : Prop where
  live : Live u F
  rows : ∀ i, Lock u F (X i) (a i)
  marked : ∀ i, P (X i) i
  size : ∀ i, 1 < (X i i).ncard
  attained : ∀ j, ∃ i, u j (X i j) = u j (F j)

variable [Finite I] [Finite G] [Nonempty I] {P : (I → Set G) → I → Prop}

theorem board (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (m : Policy u P) : ∃ F X a, Board u P F X a := by
  let := Fintype.ofFinite I
  have z := Fintype.card_pos (α := I)
  obtain ⟨X,w,b,v,y,s⟩ := labels hu n (2 * Fintype.card I) (by omega) m
  have d (j : I) : ∃ i, ∀ r, u j (X i j) ≤ u j (X r j) := by
    obtain ⟨i,_,q⟩ := Set.Finite.exists_minimalFor (fun i ↦ u j (X i j)) univ
      (by toFinite_tac) univ_nonempty
    exact ⟨i,fun r ↦ le_of_not_gt fun h ↦ h.not_ge (q (mem_univ r) h.le)⟩
  choose f h using d
  let F (j) := X (f j) j
  have e : Live u F := fun j ↦ (y (f j)).1.live j
  choose a g using fun i ↦ (y i).1.active
  refine ⟨F,X,a,e,?_,fun i ↦ (y i).2.1,fun i ↦ (y i).2.2,fun j ↦ ⟨f j,rfl⟩⟩
  intro i
  refine (y i).1.lock (fun j ↦ h j i) e ?_ (g i)
  intro j A t
  exact (y i).1.buffer (y (f j)).1 z le_rfl
    (fun l ↦ (s i l).1.trans_lt (s (f j) l).2)
    (fun l ↦ (s (f j) l).1.trans_lt (s i l).2) t

def Bad (u : I → Set G → R) (K : I → ℕ) (X : I → Set G) (i : I) :=
  Fails u X (K i) (X i)

omit [Finite I] [Finite G] [Nonempty I] in
lemma bad_policy (hu : ∀ i, StrictMono (u i)) (k : ∀ i, 0 < K i)
    (m : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    Policy u (Bad u K) := by
  intro X x p _
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ BudgetEF K u X from fun t ↦ m ⟨X,x,p,t⟩)
  have := fail_large hu (show Fails u X (K i) (X i) from f)
  have := k i
  exact ⟨i,f,by omega⟩

theorem all_owners (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (k : ∀ i, 0 < K i)
    (m : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F X a, Board u (Bad u K) F X a :=
  board hu n (bad_policy hu k m)

theorem failure (hu : ∀ i, StrictMono (u i)) (n : Nat.card I ≤ Nat.card G)
    (z : 0 < k) (m : ¬ Ceiling.Solution u k) :
    ∃ F X a, Board u (Bad u (fun _ ↦ k)) F X a :=
  all_owners hu n (fun _ ↦ z) m

end FairMany.Plateau
