module

public import LeanSmallProblems.FairLaunchMenu

/-! The maximum number of unused goods after dropping obligations for
a group is defined even when the remaining weak or strict requests
interact. Every protected subpool is checked against that same level. -/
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

def Leaves (u : I → Set G → R) (F : I → Set G) (T D : Set I) (A : Set G) (b : ℕ) :=
  Domain.Can u F (univ \ D) (T \ D) A b

def Capacity (u : I → Set G → R) (F : I → Set G) (T D : Set I) (b : ℕ) :=
  Domain.L u F (univ \ D) (T \ D) ∅ b

omit [Fintype I] in
theorem Capacity.least (c : Capacity u F T D b) (v : Leaves u F T D A s) :
    s ≤ b := c.top _ (v.mono Subset.rfl (empty_subset _) le_rfl)

omit [Fintype I] in
lemma funds_iff : Funds u F T i A ↔ Domain.ask u F (Domain.any I G) univ T i A := by
  simp [Funds,Domain.ask,Domain.pay,Domain.any]

omit [Fintype I] in
theorem Critical.available (a : Critical u F T r) (D : Set I) [Finite G] :
    ∃ b, Capacity u F T D b ∧ r ≤ b := by
  obtain ⟨X,y,t,d⟩ := a.full.realize
  have g : Domain.Gives u F univ T D ∅ X r :=
    Domain.gives_iff.mpr ⟨X,y,t,fun _ _ ↦ rfl,d.ge⟩
  obtain ⟨b,h⟩ := Domain.level g.remove
  exact ⟨b,h,(Nat.le_add_right _ _).trans (h.top _ g.remove)⟩

omit [Fintype I] in
theorem PaidRow.available [Finite G] (a : PaidRow u F T k X i) (D : Set I) :
    Leaves u F T D (Items X D) (Items X D).ncard := by
  have d : Domain.Gives u F univ T D ∅ X 0 := by
    refine ⟨X,⟨a.part.1,empty_subset _,fun j ↦ ⟨funds_iff.mp (a.funds j),fun _ ↦ rfl⟩⟩,
      Nat.zero_le _⟩
  have b := (Domain.replace_iff.mp d).2
  rwa [empty_union,zero_add] at b

omit [Fintype I] in
theorem Critical.pay [Finite G] (a : Critical u F T r)
    (m : ∀ j ∈ D, Funds u F T j (Q j)) (d : Internal Q D)
    (v : Leaves u F T D (Items Q D) s) :
    s ≤ r + (Items Q D).ncard := by
  apply a.full.lower (P := Q) (D := D)
    ⟨disjoint_empty _,fun j h ↦ funds_iff.mp (m j h),fun _ e _ f _ a b ↦ d e f a b⟩
  rwa [empty_union]

omit [Fintype I] in
theorem Critical.restrict [Finite G] (a : Critical u F T r)
    (v : Leaves u F T {i} A s) (b : B ⊆ A) (h : Funds u F T i B) :
    s ≤ r + B.ncard := by
  have d : Internal (fun _ ↦ B) {i} :=
    fun _ _ _ f e _ _ ↦ (mem_singleton_iff.mp f).trans (mem_singleton_iff.mp e).symm
  have z := a.pay (by rintro j (rfl : j = i); exact h) d
    (s := s) (by rw [single_items]; exact v.mono Subset.rfl b le_rfl)
  rwa [single_items] at z

end FairMany.Tariff
