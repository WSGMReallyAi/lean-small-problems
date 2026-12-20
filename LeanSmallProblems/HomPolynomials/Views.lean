module

public import LeanSmallProblems.HomPolynomials.Orbit
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Joint screening of local views

The input is a finite collection of occurrences of each type.  Passing
the transportation test need not produce a globally consistent colouring.
-/

@[expose] public section

namespace HomViews
open Finset

variable {I J A K : Type*} [Fintype I] [Fintype J] [PartialOrder A]

/-- An abstract assignment of true views to possibly coarser reports. -/
def Fits (x : I → A) (y : J → A) : Prop :=
  ∃ e : I ≃ J, ∀ i, x i ≤ y (e i)

open Classical in
/-- All upper sets together are necessary and sufficient for transportation. -/
theorem transport (x : I → A) (y : J → A)
    (size : Fintype.card I = Fintype.card J) :
    Fits x y ↔ ∀ u : Set A, IsUpperSet u →
      Fintype.card {i // x i ∈ u} ≤ Fintype.card {j // y j ∈ u} := by
  classical
  constructor
  · rintro ⟨e,h⟩ u hu
    exact Fintype.card_le_of_injective
      (fun i : {i // x i ∈ u} => (⟨e i, hu (h i) i.property⟩ : {j // y j ∈ u}))
      (fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq)))
  intro h
  have hall : ∀ s : Finset I, s.card ≤ #{j | ∃ i ∈ s, x i ≤ y j} := by
    intro s
    let u : Set A := {a | ∃ i ∈ s, x i ≤ a}
    have up : IsUpperSet u := by
      rintro a b hab ⟨i,hi,ha⟩
      exact ⟨i,hi,ha.trans hab⟩
    have bound := h u up
    simp only [Fintype.card_subtype] at bound
    apply le_trans _ bound
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, i,hi,le_rfl⟩
  obtain ⟨f,hf,good⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun i j => x i ≤ y j)).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,size⟩),good⟩

/-- A fixed histogram and fixed rank sum force every local comparison to be exact. -/
theorem exact_views (x z : I → A) (y : J → A)
    (r : A → ℕ) (strict : StrictMono r) (h : ∀ i, x i ≤ z i)
    (e : I ≃ J) (report : ∀ i, z i = y (e i))
    (total : ∑ j, r (y j) ≤ ∑ i, r (x i)) : ∀ i, x i = z i := by
  have eq : ∑ i, r (z i) = ∑ j, r (y j) :=
    Fintype.sum_equiv e _ _ fun i => congrArg r (report i)
  have he := HomOrbit.faithful univ (r ∘ x) (r ∘ z) _
    (fun i _ => strict.monotone (h i)) total eq
  intro i
  exact (h i).eq_of_not_lt fun lt => (strict lt).ne (he i (mem_univ _))

variable [Field K]

/-- Each test vanishes on a slice missing the target. One hit suffices. -/
theorem slices {B U : Type*} (s : Finset B) (target : U) (t : B → U → K)
    (miss : ∀ b ∈ s, t b target ≠ 0) :
    (∏ b ∈ s, t b target) ≠ 0 ∧
    ∀ u, (∃ b ∈ s, t b u = 0) → (∏ b ∈ s, t b u) = 0 := by
  exact ⟨prod_ne_zero_iff.mpr miss, fun _ ⟨b,hb,h⟩ => prod_eq_zero hb h⟩

/-- Combine the common report histogram with an independent scalar filter.
The surviving reports are all truthful, even if their underlying type
distributions were not fixed before filtering. -/
theorem screen {U : Type*} (x : U → I → A) (y : J → A)
    (r : A → ℕ) (strict : StrictMono r) (p : U → K)
    (kill : ∀ u, Fits (x u) y → (∑ i, r (x u i)) < ∑ j, r (y j) → p u = 0)
    (u : U) (live : p u ≠ 0) (z : I → A) (h : ∀ i, x u i ≤ z i)
    (e : I ≃ J) (report : ∀ i, z i = y (e i)) : ∀ i, x u i = z i := by
  have fit : Fits (x u) y := ⟨e, fun i => (h i).trans_eq (report i)⟩
  exact exact_views (x u) z y r strict h e report
    (le_of_not_gt fun lt => live (kill u fit lt))

/-- A line of competitors requires at least this degree for any polynomial
restricted to the line, regardless of the number of original variables. -/
theorem line_cost (s : Finset K) (p : Polynomial K) (a : K) (keep : p.eval a ≠ 0)
    (kill : ∀ b ∈ s, p.eval b = 0) : s.card ≤ p.natDegree := by
  classical
  have hn : p ≠ 0 := by rintro rfl; simp at keep
  have sub : s ⊆ p.roots.toFinset :=
    fun b hb => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (kill b hb))
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

/-- Apply to the vector of monomials of total degree at most q. -/
theorem independent_target {V : Type*} [AddCommGroup V] [Module K V]
    (bad : Set V) (v : V) :
    v ∉ Submodule.span K bad ↔
    ∃ f : V →ₗ[K] K, f v ≠ 0 ∧ ∀ w ∈ bad, f w = 0 := by
  constructor
  · intro hn
    obtain ⟨f,hv,hf⟩ := Submodule.exists_le_ker_of_notMem hn
    exact ⟨f,hv,fun _ hw => hf (Submodule.subset_span hw)⟩
  · rintro ⟨f,hv,hf⟩ hm
    have sub : Submodule.span K bad ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun w hw => hf w hw
    exact hv (sub hm)

omit [Fintype I] in
/-- Pointwise separation against a common forbidden set and the other
requested vectors is equivalent to simultaneous arbitrary values. -/
theorem simultaneous [Finite I] {V : Type*} [AddCommGroup V] [Module K V]
    (bad : Set V) (v : I → V) :
    (∀ i, v i ∉ Submodule.span K (bad ∪ v '' {j | j ≠ i})) ↔
    ∀ t : I → K, ∃ f : V →ₗ[K] K, (∀ w ∈ bad, f w = 0) ∧ ∀ i, f (v i) = t i := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro h t
    choose f pos kill using fun i => (independent_target _ _).mp (h i)
    refine ⟨∑ i, (t i / f i (v i)) • f i, ?_, ?_⟩
    · intro w hw
      simp [LinearMap.sum_apply, fun i => kill i w (Or.inl hw)]
    · intro i
      rw [LinearMap.sum_apply, sum_eq_single i]
      · simp [div_mul_cancel₀ _ (pos i)]
      · intro j _ hj
        have hz : f j (v i) = 0 := kill j _ (Or.inr ⟨i,Ne.symm hj,rfl⟩)
        simp [hz]
      · simp
  · intro h i
    obtain ⟨f,zero,test⟩ := h fun j => if j = i then 1 else 0
    apply (independent_target _ _).mpr
    refine ⟨f,by simp [test],?_⟩
    rintro w (hw | ⟨j,hj,rfl⟩)
    · exact zero w hw
    · exact (test j).trans (ite_eq_right hj)

end HomViews
