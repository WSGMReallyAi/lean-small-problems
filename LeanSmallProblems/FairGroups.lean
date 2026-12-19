module

public import LeanSmallProblems.FairObstruction

/-! A condition using only rankings of individual goods. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z W : I → Set G}

/-- In a counterexample, every optimum with a cap of three is accessible
from at most two multi-item positions. This reverses the obstruction for Best. -/
theorem Growing.Limited.two_roots (h : Limited u W 3) (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y) :
    (Big W).ncard ≤ 2 ∧ Accessible u W ∧
      ∀ x ∉ Rigid W ∅, ∀ l, u l {x} < u l (W l) := by
  have few : (Big W).ncard ≤ 2 := by
    by_contra! e
    exact no (h.solve hu m (by omega))
  obtain ⟨T,ht,ac,weak,strict⟩ := h.pool_or_access
  suffices T = ∅ by
    subst T
    exact ⟨few,ac rfl,fun x e i ↦ strict x e i (by simp)⟩
  by_contra t
  have many := h.many hu ht (ne_empty_iff_nonempty.mp t) strict weak
  obtain ⟨D,hd,_,c⟩ := exists_subset_ncard_eq many.le
  obtain ⟨A,ha,v,g,_⟩ := boost h.alloc hu D c.le
  obtain ⟨Y,hy,full,po,w⟩ := extend hu ha
  have low := (free_lower h.cap m).1
  refine no ⟨Y,⟨hy,full⟩,po,fun j ↦ ?_⟩
  have est := estimate (k := 4) (d := 4) ht hd hu h.toGood hy
    (fun i ↦ (v i).trans (w i)) (fun i a ↦ (g i a).trans_le (w i)) weak strict (by omega) j
  exact ⟨Y j,Subset.rfl,by omega,fun l ↦ (hu l).monotone (by simp)⟩

/-- In every such counterexample, any labeling that agrees whenever two
agents accept the same singleton must use at most two labels. -/
theorem Growing.two_labels {C : Type*} (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G = Nat.card I + 8)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y)
    (g : Good u Z) (cap : ∀ i, (Z i).ncard ≤ 3)
    (color : I → C)
    (share : ∀ i l x, u i (Z i) ≤ u i {x} → u l (Z l) ≤ u l {x} → color i = color l) :
    (range color).ncard ≤ 2 := by
  obtain ⟨A,h,v⟩ := limited_above g (by decide : 2 ≤ 3) cap
  obtain ⟨few,ac,_⟩ := h.two_roots hu m no
  let S := color ⁻¹' (color '' Big A)
  have sub : Big A ⊆ S := fun i b ↦ ⟨i,b,rfl⟩
  have closed : SinglesClosed u A S := by
    intro i hi l b e
    obtain ⟨x,t⟩ := ncard_eq_one.mp (not_not.mp b)
    have eq := share i l x ((v i).trans (by rwa [← t])) (by rw [← t]; exact v _)
    exact show color l ∈ color '' Big A by rw [← eq]; exact hi
  have inc : range color ⊆ color '' Big A := range_subset_iff.mpr (ac S sub closed)
  exact (ncard_le_ncard inc).trans (le_trans ncard_image_le few)

/-- Choose any initial matching of one distinct good per agent.
At least three groups with disjoint sets of acceptable singletons suffice.
The conclusion allows completely arbitrary rankings of incomparable larger bundles. -/
theorem eight_groups {C : Type*} (hu : ∀ i, StrictMono (u i))
    (m : Nat.card G ≤ Nat.card I + 8) (f : I → G) (inj : Injective f)
    (color : I → C) (many : 3 ≤ (range color).ncard)
    (share : ∀ i l x, u i {f i} ≤ u i {x} → u l {f l} ≤ u l {x} → color i = color l) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y := by
  by_cases e : Nat.card G = Nat.card I + 8
  · have g : Good u (fun i ↦ {f i}) := by
      refine ⟨?_,by simp,by simp [Big],by simp [Big]⟩
      intro i j x a b
      exact inj ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp b))
    by_contra no
    have := two_labels hu e no g (by simp) color share
    omega
  obtain ⟨Y,h,a,po,t⟩ := shifted_surplus (k := 4) (d := 3) hu
    (by omega) (by decide) (by omega)
  exact ⟨Y,⟨h,a⟩,po,t⟩

end FairMany
