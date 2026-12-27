module

public import LeanSmallProblems.FairLaunchShadow

/-! A common floor for a prescribed group with zero prices outside it. -/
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
theorem shadow [Finite I] [Finite G] (hu : ∀ j, StrictMono (u j))
    (h : RecoverAt u K r₀ H) (t : ∀ i, r ≤ r₀ i) (a : Space.Room u H r)
    (b : S.Nonempty) (l : S.ncard ≤ r)
    (bad : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F, Shadow u H F S r K := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨L,g⟩ := exists_gt (max 1 (Fintype.card I : ℝ))
  obtain ⟨v,d⟩ := max_lt_iff.mp g
  obtain ⟨w,z,e,p⟩ := group_rise hu (power_down u v) h t a b l bad
  choose V X r₁ c using fun i : S ↦ p i i.property
  have u' (j) : ∃ i : S, ∀ l : S, u j (V i j) ≤ u j (V l j) := by
    obtain ⟨i,_,y⟩ := Set.Finite.exists_minimalFor (fun i : S ↦ u j (V i j))
      univ (toFinite _) ⟨⟨b.choose,b.choose_spec⟩,mem_univ _⟩
    exact ⟨i,fun l ↦ le_of_not_gt fun m ↦ m.not_ge (y (mem_univ l) m.le)⟩
  choose f q using u'
  let F (j : I) := if j ∈ S then V (f j) j else H j
  refine ⟨F,fun j ↦ ?_,fun j m ↦ by simp [F,m],fun i hi ↦
    ⟨_,_,r₁ ⟨i,hi⟩,fun j ↦ ?_⟩,?_⟩
  · by_cases p : j ∈ S
    · simpa [F,p] using (r₁ (f j)).base j
    simp [F,p]
  · by_cases p : j ∈ S
    · simpa [F,p] using q j ⟨i,hi⟩
    simpa [F,p] using (r₁ ⟨i,hi⟩).base j
  exact fun _ y m o ↦ group_cap v d z e b
    (fun j k ↦ ⟨_,c (f j),by simp [F,k]⟩) y m o

end FairMany.Tariff
