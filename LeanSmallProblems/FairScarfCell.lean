module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset

/-! A finite colourful dominance lemma, following the cell argument
for the no-bullying lemma of Petri and Voorneveld. Costs are distinct
at each coordinate. Dominance here rules out *smaller* costs at all
coordinates simultaneously. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

variable {I T V : Type*} {p : I → V → ℕ} {c : V → I}
  {i j r : I} {a b z : V} {X Y D : Set V}

def Dominant (p : I → V → ℕ) (X : Set V) : Prop :=
  ∀ z, ∃ i, ∀ x ∈ X, p i x ≤ p i z

def Cell (p : I → V → ℕ) (X : Set V) : Prop :=
  Dominant p X ∧ X.ncard = Nat.card I

def Face (p : I → V → ℕ) (c : V → I) (i : I) (Y : Set V) : Prop :=
  Dominant p Y ∧ Y.ncard + 1 = Nat.card I ∧ c '' Y = {i}ᶜ

def Leader (p : I → V → ℕ) (X : Set V) (f : I → V) : Prop :=
  ∀ i, f i ∈ X ∧ ∀ x ∈ X, p i x ≤ p i (f i)

lemma Dominant.sub (d : Dominant p X) (s : Y ⊆ X) : Dominant p Y := by
  intro z
  obtain ⟨i,h⟩ := d z
  exact ⟨i,fun _ t ↦ h _ (s t)⟩

lemma Leader.range {f : I → V} (l : Leader p X f) (d : Dominant p X)
    (h : ∀ i, Injective (p i)) : Set.range f = X := by
  refine Subset.antisymm (range_subset_iff.mpr (fun i ↦ (l i).1)) ?_
  intro x t
  obtain ⟨i,s⟩ := d x
  exact ⟨i,h i (le_antisymm (s _ (l i).1) ((l i).2 _ t))⟩

variable [Finite V]

lemma leader (p : I → V → ℕ) (a : X.Nonempty) : ∃ f, Leader p X f := by
  have e (i : I) : ∃ x ∈ X, ∀ y ∈ X, p i y ≤ p i x := by
    obtain ⟨x,b,c⟩ := Set.Finite.exists_maximalFor (p i) X (by toFinite_tac) a
    exact ⟨x,b,fun y d ↦ le_of_not_gt fun h ↦ h.not_ge (c d h.le)⟩
  choose f m v using e
  exact ⟨f,fun i ↦ ⟨m i,v i⟩⟩

lemma enlarge (s : Y ⊆ X) (k : Y.ncard + 1 = X.ncard) :
    ∃ z ∉ Y, X = insert z Y := by
  obtain ⟨z,t,n⟩ := exists_of_ssubset (show Y ⊂ X from
    ⟨s,fun v ↦ by have := ncard_le_ncard v; omega⟩)
  have a := insert_subset t s
  exact ⟨z,n,(eq_of_subset_of_ncard_le a (by rw [ncard_insert_of_notMem n,k])).symm⟩

lemma two_subsets (s : Y ⊆ X) (k : Y.ncard = X.ncard) : Y = X :=
  eq_of_subset_of_ncard_le s k.ge

variable [Finite I]

omit [Finite V] in
lemma duplicate {f : I → V} (k : (range f).ncard + 1 = Nat.card I) :
    ∃ i j, i ≠ j ∧ f i = f j ∧
      ∀ r t, r ≠ t → f r = f t → (r = i ∧ t = j) ∨ (r = j ∧ t = i) := by
  have d : ¬ Injective f := by
    intro g
    rw [ncard_range_of_injective g] at k
    omega
  unfold Injective at d
  push Not at d
  obtain ⟨i,j,m,b⟩ := d
  have h (i j : I) (g : f i = f j) (z : i ≠ j) : InjOn f {i}ᶜ := by
    have t : f '' {i}ᶜ = range f := by
      refine Subset.antisymm (image_subset_range _ _) ?_
      rintro _ ⟨l,rfl⟩
      by_cases e : l = i
      · exact ⟨j,z.symm,g.symm.trans (by rw [e])⟩
      exact ⟨l,e,rfl⟩
    have := ncard_add_ncard_compl ({i} : Set I)
    rw [ncard_singleton] at this
    exact injOn_of_ncard_image_eq (by rw [t]; omega) (by toFinite_tac)
  refine ⟨i,j,b,m,?_⟩
  intro r t n e
  have pi : r = i ∨ t = i := by
    by_contra! a
    exact n (h i j m b a.1 a.2 e)
  have pj : r = j ∨ t = j := by
    by_contra! a
    exact n (h j i m.symm b.symm a.1 a.2 e)
  rcases pi with rfl|rfl <;> rcases pj with rfl|rfl <;> simp_all

end FairMany.Scarf
