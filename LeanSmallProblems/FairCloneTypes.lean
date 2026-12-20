module

public import LeanSmallProblems.FairCloneDirect

/-! Two utility functions suffice, even after adding arbitrary surplus goods
and imposing normalized diminishing returns. The exceptional participant can
be chosen after the two functions. -/
@[expose] public section
namespace FairMany.Clone
open Set Function Extension

theorem Built.two_types {I H : Type} [Finite I] [Finite H] {k : ℕ}
    {m : ℕ} (built : Built k (Nat.card I) m) (hm : m ≤ Nat.card H) :
    ∃ u : Bool → Set H → ℕ, (∀ c, StrictMono (u c)) ∧
      (∀ c, u c ∅ = 0) ∧ (∀ c, FairDivision.DR (u c)) ∧
      ∀ b : I, ¬ ∃ X, Partitioned X ∧ Efficient (fun i ↦ u (side b i)) X ∧
        EF k (fun i ↦ u (side b i)) X := by
  classical
  obtain ⟨G,t,size,⟨P⟩⟩ := built
  let := Fintype.ofFinite G
  let := Fintype.ofFinite H
  have le : Nat.card G ≤ Nat.card H := size.trans_le hm
  simp only [Nat.card_eq_fintype_card] at le
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le le
  let r := Nat.card H + 1
  let v c := rank g (P.u c) r
  choose u mono zero dr eq using fun c ↦ Reserve.ordinal (v c) (rank_strict (P.mono c))
  refine ⟨u,mono,zero,dr,?_⟩
  rintro b ⟨X,p,po,f⟩
  let w i := v (side b i)
  have efficient : Efficient w X := by
    intro Y y pay i
    exact (eq _ _ _).mp (po Y y (fun j ↦ (eq _ _ _).mpr (pay j)) i)
  have fair : EF k w X := by
    intro i j
    obtain ⟨E,h,c,l⟩ := f i j
    exact ⟨E,h,c,(eq _ _ _).mp l⟩
  have sub : Restriction (fun i ↦ P.u (side b i)) w id g X := restrict (r := r)
    (fun _ j _ ↦ ⟨j,rfl⟩) (fun _ ↦ rfl) (fun _ ↦ Nat.lt_succ_of_le (ncard_le_card _))
  obtain ⟨Y,y,q,a⟩ := sub.grouped injective_id g.injective p efficient fair.observers
  exact P.fails b rfl Y y q (Observers.ef (by decide : 0 < 1) a)

theorem two_types {I H : Type} [Finite I] [Finite H] {k : ℕ}
    (hn : 2 ≤ Nat.card I) (hk : 1 ≤ k) (hm : cloneSupply (Nat.card I) k ≤ Nat.card H) :
    ∃ u : Bool → Set H → ℕ, (∀ c, StrictMono (u c)) ∧
      (∀ c, u c ∅ = 0) ∧ (∀ c, FairDivision.DR (u c)) ∧
      ∀ b : I, ¬ ∃ X, Partitioned X ∧ Efficient (fun i ↦ u (side b i)) X ∧
        EF k (fun i ↦ u (side b i)) X := by
  obtain ⟨m,h,s⟩ := build_all hk hn
  exact h.two_types (s.trans hm)

theorem direct_two_types {I H : Type} [Finite I] [Finite H] {k : ℕ}
    (hn : 2 ≤ Nat.card I) (hk : 1 ≤ k) (hm : directSupply (Nat.card I) k ≤ Nat.card H) :
    ∃ u : Bool → Set H → ℕ, (∀ c, StrictMono (u c)) ∧
      (∀ c, u c ∅ = 0) ∧ (∀ c, FairDivision.DR (u c)) ∧
      ∀ b : I, ¬ ∃ X, Partitioned X ∧ Efficient (fun i ↦ u (side b i)) X ∧
        EF k (fun i ↦ u (side b i)) X := by
  exact (direct_build hn hk).two_types hm

end FairMany.Clone
