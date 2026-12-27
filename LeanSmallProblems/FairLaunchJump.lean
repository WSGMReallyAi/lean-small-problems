module

public import LeanSmallProblems.FairLaunchLow

/-! Dropping one strict requirement restores reserve for the same lower profile. -/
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

structure Jump (u : I → Set G → R) (H F : I → Set G) (S : Set I)
    (K r₀ : I → ℕ) (r s : ℕ) : Prop where
  low : Shadow u H F S r K
  live : S.Nonempty
  high : Domain.L u F univ S ∅ s
  short : s < r
  rows : ∀ i ∈ S, ∃ X, PaidRow u F S (K i) X i ∧ i ∈ Centre u H X r₀
  forced : ∀ i X, PaidRow u F S (K i) X i → i ∈ S

omit [Fintype I] in
theorem Shadow.jump [Finite G] (g : Shadow u H F S r K) (a : S.Nonempty)
    (h : RecoverAt u K r₀ H) (t : ∀ i, r ≤ r₀ i) :
    ∃ s, Jump u H F S K r₀ r s := by
  have c (i) (e : i ∈ S) : ∃ X, PaidRow u F S (K i) X i ∧ i ∈ Centre u H X r₀ := by
    obtain ⟨X,x,d,m,l,z⟩ := g.high e
    exact ⟨X,⟨x,d,fun j ↦ ⟨m j,l j⟩,z⟩,
      centre_owner h x d (fun j ↦ (g.up j).trans (m j)) z⟩
  obtain ⟨i,e⟩ := a
  obtain ⟨X,x,_,m,l,_⟩ := g.high e
  obtain ⟨s,q⟩ := Domain.level (Domain.all_can.mpr ⟨X,x.1,m,l⟩)
  obtain ⟨Y,y,p,f⟩ := q.realize
  obtain ⟨v,b⟩ := Domain.all_pay.mp y
  refine ⟨s,g,⟨i,e⟩,q,?_,c,?_⟩
  · exact f ▸ g.limit Y v (fun j ↦ (g.up j).trans (b j)) (fun j z ↦ (p z).2)
  intro i X a
  have z := centre_owner h a.part a.po
    (fun j ↦ (g.up j).trans (a.funds j).1) a.fail
  obtain ⟨W,w,u',b',l'⟩ := (show Projects _ _ _ _ _ from z)
  by_contra o
  apply (g.limit W w u' _).not_ge ((t i).trans b')
  exact fun j e ↦ ((a.funds j).2 e).trans_le (l' _ fun d ↦ o ((mem_singleton_iff.mp d) ▸ e))

end FairMany.Tariff
