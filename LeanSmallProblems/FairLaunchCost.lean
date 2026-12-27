module

public import LeanSmallProblems.FairLaunchJump

/-! Exact minima for compatible payments, dropping one or more elevated thresholds. -/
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
lemma Jump.less (g : Jump u H F S K r₀ r s) (e : i ∈ S) (o : i ∉ E)
    (h : E ⊆ S) :
    ∃ Y, Feasible Y ∧ Meets u H Y ∧ Improves u F Y E ∧ r₀ i ≤ (Free Y).ncard := by
  obtain ⟨X,x,y⟩ := g.rows i e
  obtain ⟨Y,a,b,c,d⟩ := (show Projects _ _ _ _ _ from y)
  refine ⟨Y,a,b,fun j z ↦ ((x.funds j).2 (h z)).trans_le (d j ?_),c⟩
  exact fun m ↦ o ((mem_singleton_iff.mp m) ▸ z)

omit [Fintype I] in
lemma Jump.max (g : Jump u H F S K r₀ r s)
    (y : Feasible Y) (v : Meets u H Y) (m : Improves u F Y S) :
    (Free Y).ncard ≤ s := by
  have c : Meets u F Y := by
    intro i
    by_cases a : i ∈ S
    · exact (m _ a).le
    rw [g.low.off i a]
    exact v i
  exact g.high.top _ (Domain.can_iff.mpr
    ⟨Y,Domain.all_pay.mpr ⟨y,c⟩,fun i e ↦ ⟨mem_univ _,m i e⟩,le_rfl⟩)

variable [Finite G]

theorem Jump.cost (g : Jump u H F S K r₀ r s) :
    (∃ X, Feasible X ∧ Meets u H X ∧ Improves u F X S ∧
      (∑ i, (X i).ncard) + s = Nat.card G) ∧
    ∀ E ⊆ S, ∀ i ∈ S \ E, ∃ Y, Feasible Y ∧ Meets u H Y ∧ Improves u F Y E ∧
      (∑ j, (Y j).ncard) + r₀ i ≤ Nat.card G ∧
      ∀ Z, Feasible Z → Meets u H Z → Improves u F Z S →
        (∑ j, (Y j).ncard) + r₀ i < (∑ j, (Z j).ncard) + r := by
  constructor
  · obtain ⟨X,x,m,f⟩ := g.high.realize
    obtain ⟨y,z⟩ := Domain.all_pay.mp x
    exact ⟨X,y,fun i ↦ (g.low.up i).trans (z i),fun j p ↦ (m p).2,
      f ▸ Domain.total y⟩
  intro E a i e
  obtain ⟨Y,y,z,m,l⟩ := g.less e.1 e.2 a
  have h := Domain.total y
  refine ⟨Y,y,z,m,by omega,fun Z v p q ↦ ?_⟩
  have := g.low.limit Z v p q
  have := Domain.total v
  omega

end FairMany.Tariff
