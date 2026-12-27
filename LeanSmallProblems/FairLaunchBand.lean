module

public import LeanSmallProblems.FairLaunchMeet

/-! The strict group uses a share in every interval of consecutive reserve levels. -/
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

omit [Fintype I] in
theorem Jump.band [Finite I] (g : Jump u H F S K r₀ r s)
    (hu : ∀ i, StrictMono (u i)) :
    Space.Room u F r ∧ Space.Cap u F (s + S.ncard) ∧ r ≤ s + S.ncard := by
  have h : Space.Cap u F (s + S.ncard) := by
    intro X x m
    by_contra! l
    obtain ⟨Y,y,p,v,f⟩ := boost_reserve hu x (b := s + 1)
      (S := S) (by omega)
    apply Nat.not_succ_le_self s
    exact f.trans (g.max y (fun j ↦ (g.low.up j).trans ((m j).trans (p j)))
      (fun j e ↦ (m j).trans_lt (v j e)))
  obtain ⟨i,a⟩ := g.live
  obtain ⟨W,_,x,m⟩ := g.low.row i a
  exact ⟨⟨W,x.feasible,m,x.room⟩,h,x.room.trans (h W x.feasible m)⟩

omit [Fintype I] in
theorem group_jump [Finite I] (hu : ∀ j, StrictMono (u j))
    (h : RecoverAt u K r₀ H) (t : ∀ i, r ≤ r₀ i) (a : Space.Room u H r)
    (b : S.Nonempty) (l : S.ncard ≤ r)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F s, Jump u H F S K r₀ r s := by
  obtain ⟨F,z⟩ := shadow hu h t a b l bad
  exact ⟨F,z.jump b h t⟩

omit [Fintype I] in
omit [Finite G] in
lemma group_room [Nonempty I]
    (h : RecoverAt u K r₀ H) (t : ∀ i, r ≤ r₀ i)
    (a : ∀ i, ∃ Y, OwnerRow u (K i) H i (r₀ i) Y) : Space.Room u H r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨Y,y⟩ := a i
  obtain ⟨W,w,m,k,_⟩ := (show Projects _ _ _ _ _ from
    centre_owner h y.part y.po y.base y.bad)
  exact ⟨W,w,m,(t _).trans k⟩

end FairMany.Tariff
