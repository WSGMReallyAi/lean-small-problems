module

public import LeanSmallProblems.FairPlateauLevels

/-! Charge flexible groups against a single locked row. There is
no comparability hypothesis between the two rows. Each reverted
coordinate can be charged only if its strict payment is lost. -/
@[expose] public section
namespace FairMany.Plateau
open Set Growing Front Scarf

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {L M k b d r t : ℕ} {v w : I → ℕ} {K : I → ℕ}

open Retain
variable {P V : I → Set G} {D E : Set I}

def Lost (u : I → Set G → R) (F X W : I → Set G) (D : Set I) :=
  D ∩ (Strong u F X \ Strong u F W)

lemma pay_three (p : Lock u F X q) (g : Meets u F W)
    (y : Plan W X P T D Y) (z : ∀ i ∈ T, u i (F i) < u i (P i)) : Meets u F Y := by
  intro i
  by_cases t : i ∈ T
  · rw [y.2.1 _ t]
    exact (z i t).le
  by_cases d : i ∈ D
  · rw [y.2.2.1 _ d]
    exact g _
  rw [y.2.2.2 _ (fun h ↦ h.elim d t)]
  exact p.base _

lemma lost_eq (y : Plan W X P T D Y) (z : ∀ i ∈ T, u i (F i) < u i (P i)) :
    Strong u F X \ Strong u F Y = Lost u F X W D := by
  ext i
  constructor
  · rintro ⟨v,n⟩
    have d : i ∈ D := by
      by_contra h
      by_cases t : i ∈ T
      · exact n (show u i (F i) < u i (Y i) by rw [y.2.1 i t]; exact z _ t)
      exact n (show u i (F i) < u i (Y i) by rw [y.2.2.2 _ (fun a ↦ a.elim h t)]; exact v)
    exact ⟨d,v,fun m ↦ n (show u i (F i) < u i (Y i) by rw [y.2.2.1 _ d]; exact m)⟩
  rintro ⟨d,v,n⟩
  exact ⟨v,fun m ↦ n (show u i (F i) < u i (W i) by rw [← y.2.2.1 _ d]; exact m)⟩

variable [Finite I] [Finite G]

theorem Lock.plan (p : Lock u F X q) (hu : ∀ j, StrictMono (u j)) (v : Live u F)
    (w : Feasible W) (g : Meets u F W) (y : Plan W X P T D Y)
    (b : Disjoint D T) (c : S ⊆ D ∪ T) (z : ∀ i ∈ T, u i (F i) < u i (P i)) :
    (Items X S).ncard + (Free W).ncard + Nat.card I + T.ncard + Credit W X S T D ≤
      Nat.card G + S.ncard + (Items P T).ncard + (Lost u F X W D).ncard ∧
    ((Items X S).ncard + (Free W).ncard + Nat.card I + T.ncard + Credit W X S T D =
      Nat.card G + S.ncard + (Items P T).ncard + (Lost u F X W D).ncard → q ∉ T) := by
  have f := y.reserve w p.part.1 (Axis.positive v g) (Axis.positive v p.base) b c
  have e := p.reserve hu y.1 (pay_three p g y z)
  rw [lost_eq y z] at e
  refine ⟨by omega,fun a t ↦ ?_⟩
  have o := e.2 (by omega)
  rw [y.2.1 _ t] at o
  exact (z q t).ne o.symm

theorem Lock.cut (p : Lock u F X q) (hu : ∀ j, StrictMono (u j)) (v : Live u F)
    (w : Feasible W) (g : Meets u F W) (l : Scale.Claim u X k j i A)
    (s : Disjoint A (Gate W X i {j})) :
    Nat.card I + k + (Free W).ncard + Credit W X {i} {j} (Path W X i {j}) ≤
      Nat.card G + (Lost u F X W (Path W X i {j})).ncard ∧
    (Nat.card I + k + (Free W).ncard + Credit W X {i} {j} (Path W X i {j}) =
      Nat.card G + (Lost u F X W (Path W X i {j})).ncard → q ≠ j) := by
  have n : i ∉ ({j} : Set I) := (l.ne hu).symm
  have t : Internal (fun _ ↦ A) {j} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨Y,y⟩ := gate_plan w p.part.1 n t (by rw [single_items]; exact l.sub)
    (by rwa [single_items])
  have a := p.plan hu v w g y (path_cut n)
    (singleton_subset_iff.mpr (Or.inl (path_root (W := W) (X := X) (i := i) (T := {j}))))
    (by rintro r (rfl : r = j); exact (p.base _).trans_lt l.want)
  rw [single_items,single_items,ncard_singleton,ncard_singleton,mem_singleton_iff] at a
  have := l.count
  exact ⟨by omega,fun h ↦ a.2 (by omega)⟩

end FairMany.Plateau
