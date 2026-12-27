module

public import LeanSmallProblems.FairLaunchGroup

/-! Simultaneously realize every possible owner in the specified group
at a common price. All selected intermediate allocations reserve the
prescribed number of goods. Their extensions improve the entire group. -/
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

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

variable [Finite G]

theorem group_rise (hu : ∀ j, StrictMono (u j)) (c : ScaleDown u p)
    (h : RecoverAt u K r₀ H) (t : ∀ i, r ≤ r₀ i) (a : Space.Room u H r)
    (b : S.Nonempty) (l : S.ncard ≤ r)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ Active w = S ∧
      ∀ i ∈ S, ∃ W X, Rise u H K S r W X i ∧ BestWith u H p w r W := by
  classical
  let : Nonempty S := b.to_subtype
  let : Nonempty I := ⟨b.choose⟩
  let R₀ (i : S) := {z : (I → Set G) × (I → Set G) | Rise u H K S r z.1 z.2 i}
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
    obtain ⟨W,⟨f,g,d⟩,v⟩ := Set.Finite.exists_minimalFor (score p (mask S y))
      {W | Feasible W ∧ Meets u H W ∧ r ≤ (Free W).ncard} (by toFinite_tac) a
    have w : BestWith u H p (mask S y) r W :=
      fun Y m e q ↦ le_of_not_gt fun b ↦ b.not_ge (v (j := Y) ⟨m,e,q⟩ b.le)
    obtain ⟨Y,y',m,k,_⟩ := boost f hu S (l.trans d)
    obtain ⟨X,x,e,q,n⟩ := extend hu y'
    obtain ⟨i,o⟩ := not_forall.mp (show ¬ BudgetEF K u X from fun u' ↦ bad ⟨X,⟨x,e⟩,q,u'⟩)
    have j : Rise u H K S r W X i := ⟨f,g,d,⟨x,e⟩,q,fun i ↦ (m i).trans (n i),
      fun i s ↦ (k i s).trans_le (n i),o⟩
    have act := j.active h (t _) c (mask_nonneg (fun i ↦ (z.1 i).1)) (yes z) mask_sub w
    let i' : S := ⟨i,mask_sub act⟩
    refine ⟨i',⟨z,⟨(W,X),j⟩,w⟩,?_⟩
    rw [← mask_in (y := y) i']
    exact act
  obtain ⟨y,z,_,d⟩ := Scarf.common cl (fun _ _ t ↦ t.1) co
  choose f e using fun i ↦ (show _ ∧ _ from d i).2
  have g := mask_nonneg (fun i ↦ (z.1 i).1)
  refine ⟨mask S y,g,Subset.antisymm mask_sub ?_,fun i l ↦
    ⟨_,_,(f ⟨i,l⟩).property,e ⟨i,l⟩⟩⟩
  intro i l
  let i' : S := ⟨i,l⟩
  have x : Rise u H K S r (f i').val.1 (f i').val.2 i := (f i').property
  exact x.active h (t i) c g (yes z) mask_sub (e i')

end FairMany.Tariff
