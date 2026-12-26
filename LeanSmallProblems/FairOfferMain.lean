module

public import LeanSmallProblems.FairOfferPair

/-! Two simultaneous bounds on the pair of minimum deletion counts.
The exceptional third claimant is found on the original fixed rows. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable [Fintype I] [Finite G]

theorem Table.bills (c : Table u P F V v) (hu : ∀ r, StrictMono (u r)) (i j : I) :
    Nat.card I + bill u F V i j + bill u F V j i ≤ Nat.card G + 1 ∧
    Nat.card I + min (bill u F V i j + (V j j).ncard)
      (bill u F V j i + (V i i).ncard) ≤ Nat.card G + 2 := by
  have a : bill u F V i j ≤ (V i i).ncard := amount_cap hu _ _ _
  have b : bill u F V j i ≤ (V j j).ncard := amount_cap hu _ _ _
  have := c.size i
  have := c.size j
  have := (c.family.rows i).2.2.2.2
  let s := (V i i).ncard + 1 - bill u F V i j
  let t := (V j j).ncard + 1 - bill u F V j i
  by_contra! d
  have := c.compare hu (i := i) (j := j) (s := s) (t := t)
    (by omega) (by omega) (by omega) (by omega)
  omega

theorem Table.budget (c : Table u P F V v) (hu : ∀ r, StrictMono (u r))
    (m : Nat.card G ≤ Nat.card I + k + d) (i j : I) :
    bill u F V i j ≤ k ∨ bill u F V j i ≤ d := by
  have := (c.bills hu i j).1
  omega

def OutsideDemand (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G)
    (K : I → ℕ) (i j : I) :=
  ∃ A ⊆ V i i, A.ncard + K i = (V i i).ncard ∧ u i A ≤ u i (F i) ∧
    u j A ≤ u j (F j) ∧ ∃ l, l ≠ i ∧ l ≠ j ∧ u l (V i l) < u l A

theorem Table.other (c : Table u (Bad u K) F V v) (hu : ∀ r, StrictMono (u r))
    (p : 0 < K i) (d : bill u F V i j ≤ K i) : OutsideDemand u F V K i j := by
  have x : Fails u (V i) (K i) (V i i) := (c.family.rows i).2.2.2.1
  have b := fail_large hu x
  obtain ⟨A,a,h,g⟩ := (amount_layer (S := {j}) (F := F) (A := V i i)
    (t := (V i i).ncard - K i) hu).mp (by unfold bill at d; omega)
  obtain ⟨l,t⟩ := Space.strict x (s := (V i i).ncard - K i) (by omega) a h
  obtain ⟨_,o⟩ := c.board
  have z := g j rfl
  refine ⟨A,a,t.count,((o.rows i).restrict hu ⟨a,fun y ↦ ?_⟩).1,
    z,l,t.ne hu,?_,t.want⟩
  · have := ncard_le_ncard y
    omega
  rintro rfl
  exact t.want.not_ge (z.trans (c.family.base _ _))

theorem Table.third (c : Table u (Bad u K) F V v) (hu : ∀ r, StrictMono (u r))
    (p : ∀ l, 0 < K l) (m : Nat.card G ≤ Nat.card I + K i + K j) :
    OutsideDemand u F V K i j ∨ OutsideDemand u F V K j i :=
  (c.budget hu m i j).imp (c.other hu (p i)) (c.other hu (p j))

theorem simultaneous [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I ≤ Nat.card G) (k : ∀ i, 0 < K i)
    (m : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F V v, Table u (Bad u K) F V v ∧
      ∀ i j, Nat.card G ≤ Nat.card I + K i + K j →
       OutsideDemand u F V K i j ∨ OutsideDemand u F V K j i := by
  obtain ⟨F,V,v,c⟩ := all_owners hu n k m
  exact ⟨F,V,v,c,fun _ _ ↦ c.third hu k⟩

end FairMany.Tariff
