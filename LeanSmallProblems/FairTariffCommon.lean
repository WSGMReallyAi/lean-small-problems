module

public import LeanSmallProblems.FairTariffScore

/-! The same positive weights make all the marked rows exact
minimizers, including against partial allocations. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}

lemma some_closed {T J : Type*} [Finite J] [TopologicalSpace T] {Q : T → J → Prop}
    (a : ∀ i, IsClosed {x | Q x i}) : IsClosed {x | ∃ i, Q x i} := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite a

lemma when_closed {T : Type*} [TopologicalSpace T] {Q : T → Prop} {b : Prop}
    (a : IsClosed {x | Q x}) : IsClosed {x | b → Q x} := by
  by_cases e : b
  · simpa only [e,true_implies]
  simp [e]

variable [Fintype I]

theorem continuous_score (p : I → Set G → ℝ) (X : I → Set G) :
    Continuous (fun w ↦ score p w X) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const

theorem best_closed (u : I → Set G → R) (p : I → Set G → ℝ) (X : I → Set G) :
    IsClosed {w | Best u p w X} := by
  unfold Best
  refine every_closed fun Y ↦ ?_
  apply when_closed
  apply when_closed
  exact isClosed_le (continuous_score p X) (continuous_score p Y)

variable [Nonempty I] [Finite G]

theorem support (s : ScaleDown u p) (hu : ∀ j, StrictMono (u j))
    (n : Nat.card I ≤ Nat.card G) (a : Policy u P) :
    ∃ (w : I → ℝ) (V : I → I → Set G), (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ i, Row u P (V i) i ∧ Best u p w (V i) := by
  let C (i : I) := {w | Roof w ∧ ∃ X : {X | Row u P X i}, Best u p w X.val}
  have h (i) : IsClosed (C i) := by
    unfold C
    rw [ofPred_and]
    refine roof_closed.inter ?_
    refine some_closed fun X ↦ ?_
    exact best_closed u p X.val
  have l (w : I → ℝ) (z : Roof w) : ∃ i, w ∈ C i ∧ 0 < w i := by
    obtain ⟨X,d,g,t,o⟩ := choose_best s z hu n
    obtain ⟨i,b,r⟩ := a X d g t
    exact ⟨i,⟨z,⟨X,d,g,t,b,r⟩,o⟩,o.positive s z hu d.1 t r⟩
  obtain ⟨w,b,f,d⟩ := Scarf.common h (fun _ _ t ↦ t.1) l
  choose X e using fun i ↦ (show _ ∧ _ from d i).2
  refine ⟨w,fun i ↦ (X i).val,fun i ↦ ?_,f,fun i ↦ ⟨(X i).property,e i⟩⟩
  obtain ⟨x,_,v,_,o⟩ := (X i).property
  exact (e i).positive s b hu x.1 v o

end FairMany.Tariff
