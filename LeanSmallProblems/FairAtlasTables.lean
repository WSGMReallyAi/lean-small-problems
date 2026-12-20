module

public import LeanSmallProblems.FairAtlasForced

/-! Exact joint demand tables across all Pareto outcomes. Only strict
witnesses below the prescribed costs have to be supplied. -/
@[expose] public section
namespace FairMany.Atlas
open Set Deletion
variable {I G : Type} {P : Set (Plan I G)} {w : Ranks I G} {E : Requests I G}
  {p : Plan I G → Table I} {u : I → Set G → ℕ}

def FitsTables (P : Set (Plan I G)) (w : Ranks I G) (E : Requests I G)
    (p : Plan I G → Table I) :=
  (∀ X ∈ P, ∀ j S, ∀ D ⊆ X j, D.ncard < p X j S → ∃ i ∈ S, E X i (X j \ D)) ∧
  (∀ X ∈ P, ∀ j S, ∃ D ⊆ X j, D.ncard ≤ p X j S ∧
    ∀ i ∈ S, ¬ Forced P w E X i (X j \ D))

def residuals (p : Plan I G → Table I) (u : I → Set G → ℕ) : Requests I G :=
  fun X i B ↦ u i (X i) < u i B ∧
    ∃ j S, i ∈ S ∧ ∃ D ⊆ X j, D.ncard < p X j S ∧ B = X j \ D

lemma Exact.fits (h : Exact P w u) (r : ∀ X ∈ P, Records (p X) u X) :
    FitsTables P w (residuals p u) p := by
  constructor
  · intro X x j S D d l
    by_contra! n
    apply l.not_ge
    refine (r X x j S _).mp ⟨D,d,le_rfl,fun i a ↦ le_of_not_gt fun t ↦ ?_⟩
    exact n i a ⟨t,j,S,a,D,d,l,rfl⟩
  intro X x j S
  obtain ⟨D,d,l,t⟩ := (r X x j S _).mpr le_rfl
  have respect : Respects P (residuals p u) u := fun _ _ _ _ a ↦ a.1
  exact ⟨D,d,l,fun i a q ↦ (h.forced respect x q).not_ge (t i a)⟩

variable [Finite G] [Finite I] [Nonempty I]

theorem tables_iff :
    (∃ E, Complete P w E ∧ FitsTables P w E p) ↔
    ∃ u : I → Set G → ℕ, Exact P w u ∧ (∀ i, u i ∅ = 0) ∧
      (∀ i, FairDivision.DR (u i)) ∧ ∀ X ∈ P, Records (p X) u X := by
  constructor
  · rintro ⟨E,h,f,g⟩
    obtain ⟨u,m,z,d,c⟩ := h.realize
    refine ⟨u,m,z,d,fun X x j S l ↦ ⟨?_,?_⟩⟩
    · rintro ⟨D,a,b,t⟩
      by_contra! n
      obtain ⟨i,v,k⟩ := f X x j S D a (b.trans_lt n)
      exact ((c X x i _).mpr (assigned x k)).not_ge (t i v)
    intro b
    obtain ⟨D,a,l,t⟩ := g X x j S
    exact ⟨D,a,l.trans b,fun i v ↦ le_of_not_gt fun q ↦ t i v ((c X x i _).mp q)⟩
  rintro ⟨u,h,_,_,r⟩
  exact ⟨residuals p u,h.complete (fun _ _ _ _ a ↦ a.1),h.fits r⟩

/-- Normal form preserving the *whole* frontier, all its comparisons, and
all budgets. Strict comparisons on unrelated bundles can be discarded. -/
theorem normalize (h : Exact P w u) (r : ∀ X ∈ P, Records (p X) u X) :
    ∃ v : I → Set G → ℕ, Exact P w v ∧ (∀ i, v i ∅ = 0) ∧
      (∀ i, FairDivision.DR (v i)) ∧ ∀ X ∈ P, Records (p X) v X :=
  tables_iff.mp ⟨residuals p u,h.complete (fun _ _ _ _ a ↦ a.1),h.fits r⟩

end FairMany.Atlas
