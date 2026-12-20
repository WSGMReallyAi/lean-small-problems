module

public import LeanSmallProblems.FairReserveExact

/-! A test specifies the target, the observers who must agree on one
deletion, and its budget. Different tests can use different deletions. -/
@[expose] public section
namespace FairMany.Reserve
open Set

abbrev Tests (A : Type*) := A → Set A → ℕ → Prop

def examine {A G : Type*} (T : Tests A) : Rule A G :=
  fun X C ↦ ∀ j S l, T j S l → ∃ E ⊆ X j, E.ncard ≤ l ∧ ∀ i ∈ S, X j \ E ∈ C i

variable {I G : Type*} {k : ℕ} {D : I → Pair G} {F : I → Bool → Set G}

def mate (i : I × Bool) := (i.1,!i.2)

/-- Only tests containing the target's partner can bind. -/
def admissible (T : Tests (I × Bool)) (k : ℕ) :=
  ∃ j, ∀ S l, T j S l → mate j ∈ S → k < l

variable [Finite G] [Finite I] [Nonempty I]

theorem Profile.test_iff (d : Profile D F k) (hk : 0 < k) (T : Tests (I × Bool)) :
    Solves (examine T) (value (bonus D F)) ↔ admissible T k := by
  constructor
  · rintro ⟨X,p,po,f⟩
    by_contra bad
    unfold admissible at bad
    push Not at bad
    have s : Solves (Partners fun _ _ (E : Set G) ↦ E.ncard ≤ k) (value (bonus D F)) := by
      refine ⟨X,p,po,?_⟩
      intro j i
      obtain ⟨S,l,t,m,c⟩ := bad (j,i)
      obtain ⟨E,_,n,r⟩ := f _ _ _ t
      exact ⟨E,n.trans c,r _ m⟩
    obtain ⟨_,n⟩ := d.bonus_paired (K := fun _ ↦ k) s
    exact lt_irrefl k n
  rintro ⟨⟨a,h⟩,t⟩
  obtain ⟨X,p⟩ := d.pile hk a h
  refine ⟨X,p.full,p.efficient d hk,?_⟩
  intro b S l test
  by_cases e : b = (a,h) ∧ (a,!h) ∈ S
  · obtain ⟨rfl,m⟩ := e
    have high := t S l test m
    obtain ⟨E,u,n,r⟩ := p.fair (K := fun _ ↦ l) d high (a,h)
    exact ⟨E,u,n,fun i _ ↦ r i⟩
  refine ⟨∅,empty_subset _,by simp,?_⟩
  intro i m
  rw [sdiff_empty]
  exact p.accept d Subset.rfl i fun u v ↦ False.elim (e ⟨u,v ▸ m⟩)

theorem all_tests (hk : 0 < k) (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ u : I × Bool → Set G → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ∀ T : Tests (I × Bool), Solves (examine T) u ↔ admissible T k := by
  obtain ⟨D,F,d⟩ := profile_exists size
  obtain ⟨u,m,z,r,e⟩ := all_rules (value (bonus D F))
    (fun i ↦ strict ((D i.1).plus_mono (F i.1) i.2))
  exact ⟨u,m,z,r,fun T ↦ (e _).trans (d.test_iff hk T)⟩

/-- The first coordinate of the matrix is the observer. -/
def directed {A : Type*} (B : A → A → ℕ) : Tests A :=
  fun j S l ↦ ∃ i, S = {i} ∧ l = B i j

omit [Finite I] [Nonempty I] in
theorem directed_iff (B : I × Bool → I × Bool → ℕ) :
    admissible (directed B) k ↔ ∃ j, k < B (mate j) j := by
  constructor
  · rintro ⟨j,t⟩
    exact ⟨j,t _ _ ⟨mate j,rfl,rfl⟩ rfl⟩
  rintro ⟨j,t⟩
  refine ⟨j,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩ e
  rwa [← mem_singleton_iff.mp e]

theorem all_matrices (hk : 0 < k) (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ u : I × Bool → Set G → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ∀ B : I × Bool → I × Bool → ℕ,
        (∃ X, Partitioned X ∧ Efficient u X ∧
          ∀ i j, ∃ E ⊆ X j, E.ncard ≤ B i j ∧ u i (X j \ E) ≤ u i (X i)) ↔
          ∃ j, k < B (mate j) j := by
  obtain ⟨u,m,z,r,t⟩ := all_tests hk size
  refine ⟨u,m,z,r,fun B ↦ ?_⟩
  rw [← directed_iff,← t]
  constructor
  · rintro ⟨X,p,e,f⟩
    refine ⟨X,p,e,?_⟩
    rintro j _ _ ⟨i,rfl,rfl⟩
    obtain ⟨E,s,n,b⟩ := f i j
    exact ⟨E,s,n,by rintro _ rfl; exact b⟩
  rintro ⟨X,p,e,f⟩
  refine ⟨X,p,e,fun i j ↦ ?_⟩
  obtain ⟨E,s,n,b⟩ := f j _ _ ⟨i,rfl,rfl⟩
  exact ⟨E,s,n,b i rfl⟩

end FairMany.Reserve
