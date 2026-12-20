module

public import LeanSmallProblems.FairSceneFiber
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Minimal

/-! A complete classification of projected budget regions at a Pareto point. -/
@[expose] public section
namespace FairMany.Deletion
open Set
variable {I J G : Type} {u : I → Set G → ℕ} {X : I → Set G}

def Region (π : Table I → J → ℕ) (u : I → Set G → ℕ) (X : I → Set G) :
    Set (J → ℕ) := {d | ∃ q ∈ Fiber u X, π q ≤ d}

def CanRegion (π : Table I → J → ℕ) (U : Set (J → ℕ)) :=
  ∃ G : Type, Finite G ∧ ∃ (u : I → Set G → ℕ) (X : I → Set G),
    Market u X ∧ Region π u X = U

def Boundary (U : Set (J → ℕ)) := {d | Minimal (· ∈ U) d}

lemma boundary_finite [Finite J] (U : Set (J → ℕ)) : (Boundary U).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a h b k ne le
  exact ne (le_antisymm le (k.2 h.1 le))

theorem region_iff [Finite I] [Nontrivial I] [Finite J] (π : Table I → J → ℕ)
    (U : Set (J → ℕ)) :
    CanRegion π U ↔ U.Nonempty ∧ IsUpperSet U ∧
      ∀ d ∈ Boundary U, ∃ q, Valid q ∧ π q = d := by
  classical
  constructor
  · rintro ⟨G,g,u,X,h,rfl⟩
    obtain ⟨q,a⟩ := h.nonempty
    refine ⟨⟨π q,q,a,le_rfl⟩,?_,?_⟩
    · rintro _ _ s ⟨r,b,t⟩
      exact ⟨r,b,t.trans s⟩
    intro d m
    obtain ⟨r,b,c⟩ := m.1
    exact ⟨r,h.valid b,le_antisymm c (m.2 ⟨r,b,le_rfl⟩ c)⟩
  rintro ⟨⟨d,a⟩,up,realize⟩
  choose q v eq using fun l : Boundary U ↦ realize l l.property
  obtain ⟨c,_,m⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) d a
  have : Finite (Boundary U) := boundary_finite U
  have ok : AtPoint (range q) := by
    refine (atPoint_iff _).mpr ⟨⟨_,mem_range_self (⟨c,m⟩ : Boundary U)⟩,finite_range _,?_⟩
    rintro _ ⟨l,rfl⟩
    exact v l
  obtain ⟨G,g,u,X,h,e⟩ := ok
  refine ⟨G,g,u,X,h,?_⟩
  ext k
  simp only [Region,e,mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨l,rfl⟩,s⟩
    rw [eq] at s
    exact up s l.property.1
  intro w
  obtain ⟨l,z,t⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) k w
  exact ⟨_,mem_range_self (⟨l,t⟩ : Boundary U),by rw [eq]; exact z⟩

def uniform (q : Table I) (j : I) := q j univ

theorem Market.uniform_iff [Finite I] [Finite G] (h : Market u X) (d : I → ℕ) :
    d ∈ Region uniform u X ↔ ∃ Y, Partitioned Y ∧ Efficient u Y ∧
      (∀ i, u i (X i) ≤ u i (Y i)) ∧
      Common (fun j D ↦ D.ncard ≤ d j) Y (contours u Y) := by
  let F : Reserve.Tests I := fun j S l ↦ S = univ ∧ l = d j
  rw [show d ∈ Region uniform u X ↔
      ∃ q ∈ Fiber u X, ∀ j S l, F j S l → q j S ≤ l by
    simp [F,Region,uniform,Pi.le_def],← h.solve]
  simp [F,Reserve.examine,Common]

end FairMany.Deletion
