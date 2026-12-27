module

public import LeanSmallProblems.FairLaunchCost

/-! A recovered allocation must drop the omitted owner's old threshold as well. -/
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
theorem Jump.drop [Finite I] (g : Jump u H F S K r₀ r s) (hu : ∀ i, StrictMono (u i))
    (y : Feasible Y) (m : Meets u H Y) (l : Improves u F Y (S \ {i}))
    (f : s + 1 < (Free Y).ncard) : u i (Y i) < u i (F i) := by
  by_contra! a
  obtain ⟨Z,z,v,e,b⟩ := boost_reserve hu y
    (show ({i} : Set I).ncard + (s + 1) ≤ (Free Y).ncard by rw [ncard_singleton]; omega)
  apply (Nat.not_succ_le_self s)
  apply b.trans
  refine g.max z (fun j ↦ (m j).trans (v j)) (fun j h ↦ ?_)
  by_cases d : j = i
  · subst j
    exact a.trans_lt (e _ rfl)
  exact (l _ ⟨h,d⟩).trans_le (v _)

omit [Fintype I] in
theorem Jump.rise [Finite I] (g : Jump u H F S K r₀ r s) (hu : ∀ i, StrictMono (u i))
    (e : i ∈ S) (v : s + 1 < r₀ i) : u i (H i) < u i (F i) := by
  obtain ⟨Y,y,m,l,f⟩ := g.less e (E := S \ {i}) (by simp) sdiff_subset
  exact (m _).trans_lt (g.drop hu y m l (v.trans_le f))

omit [Fintype I] in
theorem Jump.restricted (g : Jump u H F S K r₀ r s)
    (v : Leaves u F S {i} A t) (b : B ⊆ A) (h : Funds u F S i B) :
    t ≤ s + B.ncard := by
  have x := g.high.lower (P := fun _ ↦ B) (D := {i})
    ⟨disjoint_empty _,by rintro j (rfl : j = i); exact funds_iff.mp h,
      fun _ e _ f _ _ _ ↦ (mem_singleton_iff.mp e).trans (mem_singleton_iff.mp f).symm⟩
    (r := t) (by rw [empty_union,single_items]; exact v.mono Subset.rfl b le_rfl)
  rwa [single_items] at x

end FairMany.Tariff
