module

public import LeanSmallProblems.FairLaunchBand

/-! One common recoverable floor supports the full family of group jumps. -/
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

variable [Nonempty I] [Finite G]

omit [Fintype I] in
theorem all_jumps [Finite I] (hu : ∀ j, StrictMono (u j))
    (a : ∀ i, 0 < r₀ i) (b : ∀ i, r₀ i ≤ K i)
    (bad : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ H, Live u H ∧ RecoverAt u K r₀ H ∧
      (∀ i, ∃ Y, OwnerRow u (K i) H i (r₀ i) Y) ∧
      ∀ S : Set I, S.Nonempty → ∀ r, S.ncard ≤ r → (∀ i, r ≤ r₀ i) →
        ∃ F s, Jump u H F S K r₀ r s := by
  obtain ⟨H,h,x⟩ := reflow_at hu a (fun i ↦ Nat.le_succ_of_le (b i)) bad
  exact ⟨H,floor_live hu b x,h,x,fun _ g _ l t ↦
    group_jump hu h t (group_room h t x) g l bad⟩

theorem uniform_jumps (hu : ∀ j, StrictMono (u j)) (p : 0 < k) (q : 0 < d)
    (m : Nat.card G ≤ Nat.card I + k + d) (bad : ¬ Ceiling.Solution u k) :
    ∃ H, Live u H ∧ Recoverable u k (fun _ ↦ k) H ∧ Pools u H d ∧
      (∀ i, ∃ Y, OwnerRow u k H i k Y) ∧
      ∀ S : Set I, S.Nonempty →
        (∃ F V v, Face u (fun _ ↦ k) H S F V v) ∧
        ∀ r, S.ncard ≤ r → r ≤ k →
          ∃ F s, Jump u H F S (fun _ ↦ k) (fun _ ↦ k) r s := by
  obtain ⟨H,v,h,x,l,t⟩ := pools hu p q m (fun _ ↦ p) (fun _ ↦ le_rfl) bad
  refine ⟨H,v,h,l,x,fun S g ↦ ⟨t S g,fun r a b ↦ ?_⟩⟩
  exact group_jump hu h (fun _ ↦ b) (group_room h (fun _ ↦ b) x) g a bad

end FairMany.Tariff
