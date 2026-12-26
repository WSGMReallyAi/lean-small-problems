module

public import LeanSmallProblems.FairBalancePanel

/-! Supply bounds before fixing any coefficients. The two cases have
different quantifiers: a blocked row accounts for all demands, a
successful row must account for every bypass separately. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Ceiling

def Advance (u : I → Set G → R) (W X : I → Set G) (k : ℕ) (i : I) (h : ℕ) :=
  ∃ q A Y, Scale.Claim u X k q i A ∧ Feasible Y ∧ Meets u W Y ∧
    Y q = A ∧ (∀ j, j ≠ q → Y j = W j ∨ Y j = X j) ∧ h ≤ (Free Y).ncard

variable [Finite I] [Finite G]

theorem supply (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (e : ∀ j, u j ∅ < u j (W j)) (x : Feasible X) (v : Meets u W X)
    (f : Fails u X k (X i)) (a : ¬ Advance u W X k i h) :
    (Blocked u W X k i ∧ Nat.card I + k + (Free W).ncard + Drag u W X k i ≤ Nat.card G) ∨
    (¬ Blocked u W X k i ∧
      ∀ q A, Scale.Claim u X k q i A → Disjoint A (Gate W X i {q}) →
        Nat.card I + k + (Free W).ncard + Credit W X {i} {q} (Path W X i {q}) <
          Nat.card G + h) := by
  by_cases b : Blocked u W X k i
  · exact Or.inl ⟨b,b.threshold hu w x (Axis.positive e
      (show Meets u W W from fun _ ↦ le_rfl)) f⟩
  refine Or.inr ⟨b,?_⟩
  intro q A t d
  obtain ⟨Y,y,z,m,r,c⟩ := bypass hu w x e v t d
  have p : (Free Y).ncard < h := lt_of_not_ge fun s ↦ a ⟨q,A,Y,t,y,z,m,r,s⟩
  omega

theorem sharp (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (e : ∀ j, u j ∅ < u j (W j)) (x : Feasible X) (v : Meets u W X)
    (f : Fails u X k (X i)) (a : ¬ Advance u W X k i 1)
    (m : Nat.card G ≤ Nat.card I + k + (Free W).ncard) :
    Nat.card G = Nat.card I + k + (Free W).ncard ∧
    ((Blocked u W X k i ∧ (Gate W X i ∅).ncard = k + 1 ∧
      (∀ j ∉ Path W X i ∅, (W j).ncard = 1) ∧ Tree W X {i} (Path W X i ∅) ∧
      ∀ z ∈ Gate W X i ∅, ∃ q, Scale.Claim u X k q i (insert z (X i \ Gate W X i ∅)) ∧
        z ∈ Gate W X i {q} ∧ z ∉ W q) ∨
    (¬ Blocked u W X k i ∧ ∀ q A, Scale.Claim u X k q i A → Disjoint A (Gate W X i {q}) →
      Thin W X {i} {q} (Path W X i {q}) ∧ (W q).ncard = 1 ∧ (X q).ncard = 1)) := by
  have n := Axis.positive e (show Meets u W W from fun _ ↦ le_rfl)
  rcases supply hu w e x v f a with ⟨b,_⟩|⟨b,t⟩
  · obtain ⟨j,g,z,o,_⟩ := b.saturated hu w x n f m
    exact ⟨j,.inl ⟨b,g,z,o,fun _ r ↦ b.pin w hu f g r⟩⟩
  refine ⟨?_,Or.inr ⟨b,?_⟩⟩
  · unfold Blocked at b
    push Not at b
    obtain ⟨q,A,c,r⟩ := b
    have := t q A c (Set.disjoint_iff_inter_eq_empty.mpr r)
    omega
  intro q A l d
  have := t q A l d
  have c : Thin W X {i} {q} (Path W X i {q}) :=
    (credit_zero w x n (Axis.positive e v)).mp (by omega)
  have j : i ∉ ({q} : Set I) := (l.ne hu).symm
  exact ⟨c,c.1 _ (disjoint_singleton_right.mp (path_cut j)),c.2.1 _ ⟨Or.inr rfl,l.ne hu⟩⟩

theorem improve (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (e : ∀ j, u j ∅ < u j (W j)) (x : Feasible X) (v : Meets u W X)
    (f : Fails u X k (X i)) (z : Nat.card G < Nat.card I + k + (Free W).ncard)
    (l : Nat.card G + h ≤ Nat.card I + k + (Free W).ncard) : Advance u W X k i h := by
  by_contra a
  rcases supply hu w e x v f a with ⟨_,_⟩|⟨b,t⟩
  · omega
  unfold Blocked at b
  push Not at b
  obtain ⟨q,A,c,r⟩ := b
  have := t q A c (Set.disjoint_iff_inter_eq_empty.mpr r)
  omega

/-- No additional hypotheses on the agents' comparisons are imposed. -/
theorem at_supply [Nonempty I] (hu : ∀ j, StrictMono (u j)) (w : Feasible W)
    (e : ∀ j, u j ∅ < u j (W j)) (n : ¬ Solution u k)
    (l : Nat.card G < Nat.card I + k + (Free W).ncard) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u W X ∧ (∃ i, Fails u X k (X i)) ∧
      ∀ i, Fails u X k (X i) → Advance u W X k i (Nat.card I + k + (Free W).ncard -
        Nat.card G) := by
  obtain ⟨X,x,f,p,v⟩ := extend hu w
  obtain ⟨i,a⟩ := not_forall.mp (show ¬ UniformEF k u X from fun z ↦ n ⟨X,⟨x,f⟩,p,z⟩)
  exact ⟨X,⟨x,f⟩,p,v,⟨i,a⟩,fun _ b ↦ improve hu w e x v b l (by omega)⟩

end FairMany.Retain
