module

public import LeanSmallProblems.FairLeafJoint
public import LeanSmallProblems.FairPlateauCredit

/-! Counting the release of a reachable requester in the saturated case. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G]

lemma loss_pos (x : Feasible X) (n : i ≠ q) (d : q ∈ Path W X i ∅) :
    0 < Loss W X {i} (Path W X i {q}) := by
  have a : Disjoint ({i} : Set I) {q} := disjoint_singleton_left.mpr n
  have u : q ∉ Path W X i {q} := fun h ↦ disjoint_left.mp (path_cut n) h rfl
  by_contra! r
  have tr : Tree W X {i} (Path W X i {q}) :=
    (tree_iff (W := W) x a).mp (Nat.eq_zero_of_le_zero r)
  apply u
  suffices sub : Path W X i ∅ ⊆ Path W X i {q} from sub d
  apply force_in (disjoint_empty _) force_start
  intro j e l _ v
  by_cases b : l = q
  · subst l
    obtain ⟨z,p,s⟩ := v
    have h : z ∈ Items W (Path W X i {q}) \ Items X {i} :=
      ⟨⟨j,e,p⟩,by rw [single_items]; exact fun f ↦ n (x f s)⟩
    rw [← tr.2] at h
    obtain ⟨l,t,b',_⟩ := h
    exact (x b' s) ▸ t.1
  exact force_closed _ e _ b v

theorem release_size (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (m : Nat.card G ≤ Nat.card I + k + (Free W).ncard)
    (g : k + 1 ≤ (Gate W X i ∅).ncard) (n : i ≠ q) (d : q ∈ Path W X i ∅) :
    (W q).ncard ≤ (Released W X i q).ncard := by
  have o : q ∈ (Path W X i {q})ᶜ := fun h ↦ disjoint_left.mp (path_cut n) h rfl
  have := Plateau.excess_at w e o
  have := loss_pos x n d
  have := gate_count w x e (T := {q}) (i := i) n
  have := ncard_sdiff_add_ncard_of_subset
    (gate_antitone (W := W) (X := X) (i := i) (T := {q}) n (empty_subset _))
  unfold Released
  omega

end FairMany.Retain
