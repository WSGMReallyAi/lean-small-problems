module

public import LeanSmallProblems.FairReserveFixed
public import LeanSmallProblems.FairReserveDensity

/-! A two-type market and a family of blocks which may reuse old goods. -/
@[expose] public section
namespace FairMany.Clone
open Set Sum Reserve Function
variable {G H S I : Type} {k n : ℕ}

open Classical in
noncomputable def side (b i : I) := if i = b then false else true

structure Seed (G : Type) (k n : ℕ) where
  agents : 2 ≤ n
  goods : 2*k*n+4 ≤ Nat.card G
  u : Bool → Set G → ℕ
  mono : ∀ c, StrictMono (u c)
  small : ∀ A B, A.ncard ≤ k → n*k < B.ncard → u true A < u true B
  ties : ∀ c A B, u c A = u c B → A.ncard = B.ncard
  roof : ℕ
  bound : ∀ c A, u c A < roof
  fails : ∀ {I : Type} [Finite I] (b : I), Nat.card I = n → ∀ X,
    Partitioned X → Efficient (fun i ↦ u (side b i)) X → EF k (fun i ↦ u (side b i)) X → False

structure Deck (G H S : Type) (k : ℕ) where
  block : S → Set (G ⊕ H)
  dis : Feasible block
  upper : ∀ s, (block s).ncard ≤ 2*k+1
  fresh : ∀ s, k+1 ≤ (block s \ range inl).ncard
  first : S
  large : (block first).ncard = 2*k+1
  clear : Disjoint (block first) (range inl)
  covers : ∀ x : H, ∃ s, inr x ∈ block s
  count : Nat.card S * (2*k) ≤ Nat.card H

def base (A : Set (G ⊕ H)) : Set G := inl ⁻¹' A
def Wins (F : Deck G H S k) (A : Set (G ⊕ H)) := ∃ s, k < (F.block s ∩ A).ncard
def Full (F : Deck G H S k) (A : Set (G ⊕ H)) := ∃ s, (F.block s).ncard = 2*k+1 ∧ F.block s ⊆ A

variable {A B : Set (G ⊕ H)} {F : Deck G H S k} {b i : I}

lemma Full.wins (h : Full F A) : Wins F A := by
  obtain ⟨s,z,t⟩ := h
  exact ⟨s,by rw [inter_eq_self_of_subset_left t,z]; omega⟩


open Classical in
noncomputable def level (P : Seed G k n) (F : Deck G H S k) (b i : I)
    (A : Set (G ⊕ H)) :=
  if i ≠ b ∧ Full F A then P.roof + 1
  else if i ≠ b ∧ Wins F A then P.roof
  else P.u (side b i) (base A)

lemma level_base (P : Seed G k n) (F : Deck G H S k) (b i : I) (A : Set (G ⊕ H)) :
    P.u (side b i) (base A) ≤ level P F b i A := by
  have z := P.bound (side b i) (base A)
  unfold level; split_ifs <;> omega

lemma level_win (P : Seed G k n) (F : Deck G H S k) (e : i ≠ b) (a : Wins F A) :
    P.roof ≤ level P F b i A := by
  unfold level; rw [ite_eq_left (And.intro e a)]; split <;> omega

lemma level_full (P : Seed G k n) (F : Deck G H S k) (e : i ≠ b) (a : Full F A) :
    level P F b i A = P.roof + 1 := ite_eq_left ⟨e,a⟩

lemma level_mono [Finite G] [Finite H] (P : Seed G k n) (F : Deck G H S k) (b i : I) :
    Monotone (level P F b i) := by
  intro A B u
  by_cases e : i ≠ b ∧ Full F A
  · obtain ⟨s,z,t⟩ := e.2
    rw [level_full P F e.1 e.2,level_full P F e.1 (show Full F B from ⟨s,z,t.trans u⟩)]
  by_cases f : i ≠ b ∧ Wins F A
  · obtain ⟨s,t⟩ := f.2
    exact le_trans (le_of_eq (by rw [level,ite_eq_right e,ite_eq_left f]))
      (level_win P F f.1 (show Wins F B from
        ⟨s,t.trans_le (ncard_le_ncard (inter_subset_inter Subset.rfl u))⟩))
  rw [level,ite_eq_right e,ite_eq_right f]
  exact ((P.mono _).monotone (preimage_mono u)).trans (level_base _ _ _ _ _)

end FairMany.Clone
