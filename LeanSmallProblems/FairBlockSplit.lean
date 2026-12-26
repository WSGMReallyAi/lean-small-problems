module

public import LeanSmallProblems.FairBlockCut

/-! Equality of the two item pools, together with which side can
be reduced to a matching of singletons. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap
variable {e f s : ℕ} {p : I}

structure Divide (W X : I → Set G) (i j : I) (D : Set I) : Prop where
  left : i ∈ D
  right : j ∉ D
  pool : Items W D = Items X D
  basic : ∀ l ∈ D, l ≠ i → (X l).ncard = 1
  other : ∀ l ∉ D, l ≠ j → (W l).ncard = 1

lemma Divide.ne (c : Divide W X i j D) : i ≠ j :=
  fun h ↦ c.right (h ▸ c.left)

lemma Divide.separate (c : Divide W X i j D) (w : Feasible W) :
    Disjoint (Items X D) (Items W Dᶜ) := by
  rw [← c.pool]
  exact items_dis w disjoint_compl_right

lemma Divide.bags (c : Divide W X i j D) (w : Feasible W) : Disjoint (X i) (W j) :=
  disjoint_left.mpr fun _ s t ↦ disjoint_left.mp (c.separate w) ⟨i,c.left,s⟩ ⟨j,c.right,t⟩

variable [Finite I] [Finite G]

theorem divide (w : Partitioned W) (x : Partitioned X) (v : ∀ l, (W l).Nonempty)
    (t : ∀ l, (X l).Nonempty) (n : i ≠ j)
    (m : Nat.card G ≤ Nat.card I + k + b)
    (h : k < (Gate W X i {j}).ncard) (g : b < (Gate X W j {i}).ncard) :
    Nat.card G = Nat.card I + k + b ∧ (X i).ncard = k + 1 ∧ (W j).ncard = b + 1 ∧
      Divide W X i j (Path W X i {j}) := by
  let D := Path W X i {j}
  let E := Path X W j {i}
  have r : i ∈ D := path_root
  have p : j ∈ Dᶜ := disjoint_singleton_right.mp (path_cut (show i ∉ ({j} : Set I) from n))
  obtain ⟨a,l,_,c,o,e⟩ := large_gate w.1 x.1 v n m (g.trans_le (ncard_le_ncard gate_sub)) h
  obtain ⟨_,y,_,_,u,_⟩ := large_gate x.1 w.1 t n.symm (k := b) (b := k) (by omega)
    (h.trans_le (ncard_le_ncard gate_sub)) g
  have f : E ⊆ Dᶜ :=
    force_in (disjoint_singleton_right.mpr (fun q ↦ q r)) (singleton_subset_iff.mpr p)
      (fun j s i _ ↦ reverse_closed c j s i (notMem_empty _))
  have z (l) (d : l ∈ D) (h : l ≠ i) : (X l).ncard = 1 :=
    u l (fun a ↦ f a d) h
  refine ⟨a,y,l,r,p,eq_of_subset_of_ncard_le (closed_items x c) ?_,z,o⟩
  have := excess_eq w.1 v D
  have := excess_eq x.1 t D
  have := excess_at x.1 t r
  have := (excess_zero (D := D \ {i}) x.1 t).mpr (fun l h ↦ z l h.1 h.2)
  change Excess W D = k at e
  change (Items X D).ncard ≤ (Items W D).ncard
  omega

end FairMany.Plateau
