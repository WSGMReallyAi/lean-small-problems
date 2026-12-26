module

public import LeanSmallProblems.FairPlateauCross

/-! If one owner cannot reach the other, the two small packages
can be retained. In the other case at least one old item enters
the exempt recipient and cannot be charged as an obstruction. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

open Swap

lemma path_last (n : i ≠ j) :
    j ∈ Path W X i ∅ ↔ (Items W (Path W X i {j}) ∩ X j).Nonempty := by
  have b : i ∉ ({j} : Set I) := n
  have d : j ∉ Path W X i {j} := disjoint_singleton_right.mp (path_cut b)
  constructor
  · intro a
    by_contra t
    have c : Retain.Closed W X ∅ (Path W X i {j}) := by
      rintro l u r _ ⟨z,e,v⟩
      by_cases g : r = j
      · exact (t ⟨z,⟨l,u,e⟩,by rwa [← g]⟩).elim
      exact force_closed _ u _ g ⟨z,e,v⟩
    exact d (force_in (disjoint_empty _) force_start c a)
  rintro ⟨z,⟨l,u,e⟩,v⟩
  exact force_closed _ (force_mono (empty_subset _) (disjoint_singleton_left.mpr b) u).1
    _ (notMem_empty _) ⟨z,e,v⟩

variable [Finite G] [Finite I] {p : I}

theorem path_loss (x : Feasible X) (n : i ≠ j) (v : j ∈ Path W X i ∅) :
    1 ≤ Loss W X {i} (Path W X i {j}) := by
  let D := Path W X i {j}
  have b : i ∉ ({j} : Set I) := n
  have d : j ∉ D := disjoint_singleton_right.mp (path_cut b)
  obtain ⟨z,a,t⟩ := (path_last n).mp v
  have f := link_items (D := D) (W := W) (S := {i}) x
  have g : Items (Retain.Link W X D) (D \ {i}) ⊂ Items W D \ Items X {i} := by
    refine ⟨f,?_⟩
    intro h
    have p : z ∉ Items X {i} := by rw [single_items]; exact fun e ↦ n (x e t)
    obtain ⟨l,r,s⟩ := h ⟨a,p⟩
    exact d (x s.1 t ▸ r.1)
  have := ncard_lt_ncard g
  have := items_bound (link_ok x) (links (W := W) (disjoint_singleton_left.mpr b))
  have := ncard_sdiff_add_ncard_of_subset (show {i} ⊆ D from force_start)
  change 1 ≤ (Items W D \ Items X {i}).ncard + ({i} : Set I).ncard - D.ncard
  unfold D Path at *
  omega

theorem path_gate (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (n : i ≠ j) (g : j ∈ Path W X i ∅) :
    (Gate W X i {j}).ncard + Nat.card I + (W j).ncard ≤ Nat.card G + 1 := by
  have b : i ∉ ({j} : Set I) := n
  have d : j ∈ (Path W X i {j})ᶜ := disjoint_singleton_right.mp (path_cut b)
  have := excess_at w e d
  have := gate_count w x e b
  have := path_loss x n g
  omega

theorem Lock.edge (x : Lock u F X q) (w : Lock u F W p) (hu : ∀ j, StrictMono (u j))
    (e : Live u F) (n : i ≠ j)
    (v : 2 * (Nat.card G + 2) < Nat.card I + 2 * ((X i).ncard + (W j).ncard)) :
    j ∈ Path W X i ∅ ∧
      (Gate W X i {j}).ncard + Nat.card I + (W j).ncard ≤ Nat.card G + 1 := by
  have h : j ∈ Path W X i ∅ := by
    by_contra h
    have := x.path w hu e h
    have := ncard_le_card (Changes u F X W)
    omega
  exact ⟨h,path_gate w.part.1 x.part.1 (Axis.positive e w.base) n h⟩

end FairMany.Plateau
