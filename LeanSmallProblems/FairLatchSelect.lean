module

public import LeanSmallProblems.FairLatchRise

/-! A common system of weights for each requested group, with exogenous floors. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T D : Set I} {A B : Set G}
  {k b d r t : ℕ} {a : G} {K : I → ℕ}

open Tariff Scarf Plateau
variable {b₀ : I → ℕ} {s : ℕ}
  {w : I → ℝ} {p : I → Set G → ℝ}


variable [Fintype I] [Finite G]

theorem Terms.select (d : Terms u H k S b₀)
    (hu : ∀ j, StrictMono (u j)) (v : 0 < k) (c : ScaleDown u p)
    (t : ∀ i ∈ S, b₀ i + r ≤ k + 1) (a : Space.Room u H r)
    (l : S.ncard ≤ r) (bad : ¬ Solution u k) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ Active w = S ∧
      ∀ i ∈ S, ∃ W F Y, Advance u H k r S W F Y i ∧ BestWith u H p w r W := by
  classical
  have : Nonempty S := d.live.to_subtype
  let R₀ (i : S) := {z : (I → Set G) × (I → Set G) × (I → Set G) |
    Advance u H k r S z.1 z.2.1 z.2.2 i}
  let C (i : S) := {y : S → ℝ | Roof y ∧
    ∃ z : R₀ i, BestWith u H p (mask S y) r z.val.1}
  have cl (i : S) : IsClosed (C i) := by
    unfold C
    rw [ofPred_and]
    refine roof_closed.inter (some_closed fun z ↦ ?_)
    exact (bestWith_closed u H p r z.val.1).preimage (mask_continuous S)
  have yes {y : S → ℝ} (z : Roof y) : (Active (mask S y)).Nonempty := by
    obtain ⟨i,q⟩ := Roof_positive z
    exact ⟨i,show 0 < mask S y i by rwa [mask_in]⟩
  have co (y : S → ℝ) (z : Roof y) : ∃ i, y ∈ C i ∧ 0 < y i := by
    obtain ⟨W,⟨f,g,b⟩,q⟩ := Set.Finite.exists_minimalFor (score p (mask S y))
      {W | Feasible W ∧ Meets u H W ∧ r ≤ (Free W).ncard} (by toFinite_tac) a
    have w : BestWith u H p (mask S y) r W :=
      fun Y m e h ↦ le_of_not_gt fun j ↦ j.not_ge (q (j := Y) ⟨m,e,h⟩ j.le)
    obtain ⟨F,Y,i,x⟩ := d.advance hu v bad l f g b
    have act := x.active hu d t c (mask_nonneg (fun i ↦ (z.1 i).1)) (yes z) mask_sub w
    let i' : S := ⟨i,mask_sub act⟩
    refine ⟨i',⟨z,⟨(W,F,Y),x⟩,w⟩,?_⟩
    rw [← mask_in (y := y) i']
    exact act
  obtain ⟨y,z,_,rows⟩ := Scarf.common cl (fun _ _ t ↦ t.1) co
  choose f e using fun i ↦ (show _ ∧ _ from rows i).2
  have g := mask_nonneg (fun i ↦ (z.1 i).1)
  refine ⟨mask S y,g,Subset.antisymm mask_sub ?_,fun i l ↦
    ⟨_,_,_,(f ⟨i,l⟩).property,e ⟨i,l⟩⟩⟩
  intro i l
  let i' : S := ⟨i,l⟩
  have x : Advance u H k r S (f i').val.1 (f i').val.2.1 (f i').val.2.2 i :=
    (f i').property
  exact x.active hu d t c g (yes z) mask_sub (e i')

end FairMany.Ceiling
