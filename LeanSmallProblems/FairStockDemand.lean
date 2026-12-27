module

public import LeanSmallProblems.FairStockSpan

/-! Disjoint demands may originate from different Pareto points.
Their total size is charged against the same partial allocation. -/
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

variable [Nonempty I] [Finite G]

theorem Level.collect (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (b : Internal Q S) (d : Disjoint (Items Q S) (Items X Sᶜ))
    (m : ∀ j ∈ S, ∃ A, Quote u p r j A ∧ u j A < u j (Q j)) :
    (Items X S).ncard ≤ (Items Q S).ncard := by
  have l : (∅ ∪ S)ᶜ = Sᶜ := by simp
  have s : Split X X Q S ∅ :=
    ⟨empty_disjoint _,b,by simp [Items],by rwa [l],by simp [Items]⟩
  obtain ⟨Y,y⟩ := s.plan x.feasible x.feasible
  have a := y.balance (empty_disjoint S)
  rw [l,show Items X ∅ = ∅ by ext; simp [Items],ncard_empty] at a
  have z := Domain.stock_count x.feasible S
  rw [(x.stage hu g).left] at z
  by_contra! e
  apply (show r < (Free Y).ncard by omega).not_ge
  apply x.strict hu g y.1 (b := r) (by omega)
  intro j
  by_cases h : j ∈ S
  · rw [y.2.1 j h]
    exact Or.inr (m j h)
  rw [y.2.2.2 j (l.symm ▸ (show j ∈ Sᶜ from h))]
  exact Or.inl le_rfl

theorem Level.family (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (b : Internal Q S) (d : Disjoint (Items Q S) (Items X Sᶜ))
    (m : ∀ j ∈ S, ∃ t ≤ r, ∃ W k i, Level u p t W ∧ Scale.Claim u W k j i (Q j)) :
    (Items X S).ncard ≤ (Items Q S).ncard := by
  apply x.collect hu g b d
  intro j a
  obtain ⟨t,e,W,_,_,w,c⟩ := m j a
  exact ⟨W j,⟨t,e,W,w,le_rfl⟩,c.want⟩

theorem Level.single (x : Level u p r X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (w : Level u p t W) (a : t ≤ r)
    (e : Scale.Claim u W k j i A) (s : A ⊆ X j ∪ Free X) :
    (X j).ncard ≤ A.ncard := by
  have b : Internal (fun _ ↦ A) {j} :=
    fun _ _ _ h f _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp f).symm
  have d : Disjoint (Items (fun _ : I ↦ A) {j}) (Items X {j}ᶜ) := by
    rw [single_items]
    apply disjoint_left.mpr
    rintro z t ⟨l,o,h⟩
    exact (s t).elim (fun v ↦ o (x.feasible h v)) (fun v ↦ v _ h)
  have z := x.family hu g b d (by
    rintro l (rfl : l = j)
    exact ⟨t,a,W,k,i,w,e⟩)
  rwa [single_items,single_items] at z

end FairMany.Tariff
