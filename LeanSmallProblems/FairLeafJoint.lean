module

public import LeanSmallProblems.FairLeafLaminar

/-! Jointly grant strict requests once every requester releases a full residual. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front Swap

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T U : Set I}
  {A B : Set G} {k r b s h d : ℕ} {a : G}


def Jointly (u : I → Set G → R) (W X : I → Set G) (k : ℕ) (i : I) :=
  ∃ T P Y, Batch u X k i T P ∧ Plan W X P T (Path W X i T) Y

lemma batch_free (hu : ∀ j, StrictMono (u j))
    (b : Batch u X k i T P) (s : ∀ j ∈ T, ∃ l ∈ T, P j ⊆ Released W X i l) :
    Disjoint (Items P T) (Gate W X i T) := by
  rw [disjoint_left]
  rintro a ⟨j,e,g⟩ d
  obtain ⟨l,t,p⟩ := s j e
  exact (p g).2 (gate_antitone (b.none hu) (singleton_subset_iff.mpr t) d)

lemma jointly_single (hu : ∀ j, StrictMono (u j)) (w : Feasible W) (x : Feasible X)
    (a : ¬ Blocked u W X k i) : Jointly u W X k i := by
  unfold Blocked at a
  push Not at a
  obtain ⟨q,A,g,y⟩ := a
  have c : Batch u X k i {q} (fun _ ↦ A) := by
    refine ⟨singleton_nonempty _,?_,fun _ t ↦ mem_singleton_iff.mp t ▸ g⟩
    exact fun _ _ _ u v _ _ ↦ (mem_singleton_iff.mp u).trans (mem_singleton_iff.mp v).symm
  obtain ⟨Y,p⟩ := gate_plan w x (c.none hu) c.2.1 c.sub
    (by rw [single_items,disjoint_iff_inter_eq_empty]; exact y)
  exact ⟨_,_,Y,c,p⟩

variable [Finite I] [Finite G]

theorem jointly_released (hu : ∀ j, StrictMono (u j)) (w : Feasible W) (x : Feasible X)
    (f : Fails u X k (X i)) (e : (X i).ncard = k + s)
    (p : ∀ j ∈ Wants u X k i, s ≤ (Released W X i j).ncard) :
    Jointly u W X k i := by
  obtain ⟨T,Q,b,h⟩ := stock_cycle (P := Released W X i) f e
    (fun j h ↦ ⟨p j h,sdiff_subset.trans gate_sub⟩)
    (fun _ v _ t ↦ nested_or_disjoint (W := W) (Wants.ne hu t) (Wants.ne hu v))
  obtain ⟨Y,y⟩ := gate_plan w x (b.none hu) b.2.1 b.sub (batch_free hu b h)
  exact ⟨_,_,Y,b,y⟩

end FairMany.Retain
