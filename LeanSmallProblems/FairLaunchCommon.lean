module

public import LeanSmallProblems.FairLaunchWeight

/-! The labels are assigned to completed Pareto optima, but the
weights support their partial predecessors at one common reserve.
The extension rule is independent of the label eventuality. -/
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

structure Advance (u : I → Set G → R) (P₀ : (I → Set G) → I → (I → Set G) → Prop)
    (K : I → ℕ) (W X : I → Set G) (j i : I) : Prop where
  part : Partitioned X
  po : Efficient u X
  meet : Meets u W X
  gain : u j (W j) < u j (X j)
  rule : P₀ W j X
  fail : Fails u X (K i) (X i)

variable [Nonempty I] [Finite G]

theorem launch_common (s : ScaleDown u p) (v : ∀ i A, 0 < p i A)
    (hu : ∀ j, StrictMono (u j)) (n : Nat.card I + r ≤ Nat.card G)
    (a : ∀ i, r ≤ K i) (b : ExtensionRule u r P₀)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ (w : I → ℝ) (V₀ V₁ : I → I → Set G) (j₀ : I → I), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ i, Advance u P₀ K (V₀ i) (V₁ i) (j₀ i) i ∧
        w ∈ CoverSlot u p r (V₀ i) (j₀ i) := by
  let R₀ (i : I) := {c : (I → Set G) × (I → Set G) × I |
    Advance u P₀ K c.1 c.2.1 c.2.2 i}
  let C (i : I) := {w : I → ℝ | Roof w ∧ ∃ c : R₀ i, w ∈ CoverSlot u p r c.val.1 c.val.2.2}
  have h (i) : IsClosed (C i) := by
    unfold C
    rw [ofPred_and]
    exact roof_closed.inter (some_closed fun _ ↦ slot_closed u p r _ _)
  have l (w : I → ℝ) (z : Roof w) : ∃ i, w ∈ C i ∧ 0 < w i := by
    obtain ⟨W,o⟩ := level hu (fun i A ↦ w i * p i A) n
    obtain ⟨j,t⟩ := lead_exists (fun i A ↦ w i * p i A) W
    obtain ⟨X,x,d,m,g,q⟩ := b W o.feasible o.live o.room j
    obtain ⟨i,f⟩ := not_forall.mp (show ¬ BudgetEF K u X from
      fun r ↦ bad ⟨X,x,d,r⟩)
    have e : Advance u P₀ K W X j i := ⟨x,d,m,g,q,f⟩
    exact ⟨i,⟨z,⟨(W,X,j),e⟩,o,t⟩,slot_positive s v hu z ⟨o,t⟩ x.1 m g
      ((a i).trans_lt (fail_large hu e.fail))⟩
  obtain ⟨w,z,d,f⟩ := Scarf.common h (fun _ _ t ↦ t.1) l
  choose c e using fun i ↦ (show _ ∧ _ from f i).2
  refine ⟨w,fun i ↦ (c i).val.1,fun i ↦ (c i).val.2.1,fun i ↦ (c i).val.2.2,?_,d,
    fun i ↦ ⟨(c i).property,e i⟩⟩
  intro i
  have t : Advance u P₀ K (c i).val.1 (c i).val.2.1 (c i).val.2.2 i := (c i).property
  exact slot_positive s v hu z (e i) t.part.1 t.meet t.gain
    ((a i).trans_lt (fail_large hu t.fail))

end FairMany.Tariff
