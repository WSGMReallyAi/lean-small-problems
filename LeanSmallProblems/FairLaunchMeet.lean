module

public import LeanSmallProblems.FairLaunchProtect

/-! Feasible simultaneous requests, with arbitrary index type, force a common owner. -/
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

omit [Fintype I] in
lemma Jump.members (g : Jump u H F S K r₀ r s)
    (x : Partitioned X) (p : Efficient u X) (v : Meets u H X)
    (l : Improves u F X S) (b : Fails u X (K i) (X i)) : i ∈ S := by
  refine g.forced _ X ⟨x,p,fun j ↦ ⟨?_,l j⟩,b⟩
  by_cases a : j ∈ S
  · exact (l _ a).le
  rw [g.low.off j a]
  exact v j

omit [Fintype I] in
theorem Jump.possible (g : Jump u H F S K r₀ r s) :
    S = {i | ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u H X ∧
      Improves u F X S ∧ Fails u X (K i) (X i)} := by
  ext i
  constructor
  · intro a
    obtain ⟨X,x,p,v,l,f⟩ := g.low.high a
    exact ⟨X,x,p,fun j ↦ (g.low.up j).trans (v j),l,f⟩
  rintro ⟨X,x,p,v,l,f⟩
  exact g.members x p v l f

omit [Fintype I] in
theorem Jump.common [Finite I] [Nonempty I] [Finite G] {α : Type*}
    {D : α → Set I} {B : α → I → Set G} {h t : α → ℕ}
    (hu : ∀ j, StrictMono (u j)) (j : ∀ z, Jump u H (B z) (D z) K r₀ (h z) (t z))
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X)
    (y : Feasible Y) (v : Meets u H Y) (m : ∀ z, Improves u (B z) Y (D z)) :
    ∃ i, ∀ z, i ∈ D z := by
  obtain ⟨X,x,e,p,d⟩ := extend hu y
  obtain ⟨i,q⟩ := not_forall.mp (show ¬ BudgetEF K u X from
    fun b ↦ bad ⟨X,⟨x,e⟩,p,b⟩)
  exact ⟨i,fun z ↦ (j z).members ⟨x,e⟩ p (fun l ↦ (v l).trans (d l))
    (fun l a ↦ (m z l a).trans_le (d l)) q⟩

end FairMany.Tariff
