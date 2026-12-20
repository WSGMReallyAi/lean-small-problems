module

public import LeanSmallProblems.FairBudgetBox

/-! Uniform budgets for an arbitrary population and a bounded supply.
The numerical upper bound is separated from the true threshold. -/
@[expose] public section
namespace FairMany
open Set

variable {M m k : ℕ}

/-- A budget for all finite nonempty populations and all supplies up to M.
The cover criterion makes this independent of utility representation. -/
def AllSizes (M k : ℕ) : Prop :=
  ∀ (I G : Type) [Finite I] [Nonempty I] [Finite G], Nat.card G ≤ M →
    Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k)

theorem AllSizes.solve (h : AllSizes M k) {I G : Type} [Finite I] [Nonempty I] [Finite G]
    {R : Type*} [LinearOrder R] {u : I → Set G → R}
    (size : Nat.card G ≤ M) (hu : ∀ i, StrictMono (u i)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  (h I G size).solve hu

theorem AllSizes.mono {L l : ℕ} (h : AllSizes M k) (a : L ≤ M) (b : k ≤ l) :
    AllSizes L l := by
  intro I G _ _ _ size
  apply (uniform_cover_iff l).mpr
  intro v hv
  obtain ⟨Y,p,o,f⟩ := h.solve (size.trans a) hv
  refine ⟨Y,p,o,fun j ↦ ?_⟩
  obtain ⟨D,s,c,w⟩ := f j
  exact ⟨D,s,c.trans b,w⟩

theorem population_upper (h : populationBudget M ≤ k) : AllSizes M k := by
  intro I G _ _ _ size
  apply (uniform_cover_iff k).mpr
  intro u hu
  obtain ⟨hk,test⟩ := populationBudget_iff.mp h
  by_cases n : Nat.card I ≤ 2
  · have := (rim_small_start hk (lo := 3) (by omega) le_rfl).mp test
    exact at_most_two hu n hk (by omega)
  exact (test _ _ _ (by omega : 3 ≤ Nat.card I) size le_rfl).solve hu hk

/-- Necessary bound for a single two-person market size. -/
theorem bool_bound {G : Type*} [Finite G]
    (h : Passes (I := Bool) (G := G) (Common fun _ D ↦ D.ncard ≤ k)) :
    Nat.card G ≤ if k = 0 then 0 else 4 * k + 3 := by
  have pair : Nat.card G ≤ if k + k = 0 then 0 else 2 * k + 2 * k + 3 := by
    apply (FairDivision.sharp_dr (G := G) (a := k) (b := k)).mp
    intro u v hu hv _ _ _ _
    let w (i : Bool) := if i = true then u else v
    have strict (i) : StrictMono (w i) := by unfold w; split <;> assumption
    obtain ⟨Y,⟨f,full⟩,po,fair⟩ := h.solve strict
    change UniformEF k w Y at fair
    have eq : Y false = (Y true)ᶜ := by
      ext x
      refine ⟨fun a b ↦ Bool.false_ne_true (f a b),fun a ↦ ?_⟩
      obtain ⟨i,p⟩ := full x
      by_cases e : i = true
      · exact False.elim (a (e ▸ p))
      have : i = false := by simpa using e
      rwa [this] at p
    refine ⟨Y true,?_,?_,?_⟩
    · obtain ⟨D,_,c,d⟩ := fair false
      exact ⟨D,c,by simpa [w,eq] using d true⟩
    · obtain ⟨D,_,c,d⟩ := fair true
      exact ⟨D,c,by simpa [w,eq] using d false⟩
    intro T a b
    let X (i : Bool) := if i = true then T else Tᶜ
    have dis : Feasible X := by
      intro i j x p q
      have val (l : Bool) (h : x ∈ X l) : (l = true ↔ x ∈ T) := by
        by_cases e : l = true
        · simp [X,e] at h; simp [e,h]
        simp [X,e] at h; simp [e,h]
      have z := (val i p).trans (val j q).symm
      simpa using z
    have pay (i : Bool) : w i (Y i) ≤ w i (X i) := by
      by_cases e : i = true
      · simpa [w,X,e] using a
      have : i = false := by simpa using e
      simpa [w,X,this,eq] using b
    exact ⟨by simpa [w,X] using po X dis pay true,by simpa [w,X,eq] using po X dis pay false⟩
  by_cases hk : k = 0
  · simpa [hk] using pair
  rw [ite_eq_right hk]
  rw [ite_eq_right (show k + k ≠ 0 by omega)] at pair
  omega

/-- Two-agent obstructions also obstruct a single budget for all populations. -/
theorem AllSizes.lower (h : AllSizes M k) : M ≤ if k = 0 then 0 else 4 * k + 3 := by
  simpa using bool_bound (h Bool (Fin M) (Nat.card_fin M).le)

/-- Only these sizes can witness failure inside the rectangle. -/
def UnresolvedSize (M k n m : ℕ) : Prop :=
  3 ≤ n ∧ m ≤ M ∧ n + k + min k (Nat.sqrt (4 * k + 11) - 1) < m ∧ ¬ RimRange n m k

theorem allSizes_iff (hk : 0 < k) :
    AllSizes M k ↔ M ≤ 4 * k + 3 ∧
      ∀ (I G : Type) [Finite I] [Nonempty I] [Finite G],
        UnresolvedSize M k (Nat.card I) (Nat.card G) →
          Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) := by
  constructor
  · intro h
    exact ⟨by simpa [hk.ne'] using h.lower,fun I G _ _ _ s ↦ h I G s.2.1⟩
  rintro ⟨two,rest⟩ I G _ _ _ size
  by_cases s : UnresolvedSize M k (Nat.card I) (Nat.card G)
  · exact rest I G s
  apply (uniform_cover_iff k).mpr
  intro u hu
  by_cases n : Nat.card I ≤ 2
  · exact at_most_two hu n hk (by omega)
  by_cases r : RimRange (Nat.card I) (Nat.card G) k
  · exact r.solve hu hk
  have a : 1 ≤ Nat.sqrt (4 * k + 11) := Nat.le_sqrt.mpr (by omega)
  apply rim_surplus (d := Nat.sqrt (4 * k + 11) - 1) hu hk
  · rw [Nat.sub_add_cancel a]
    exact Nat.sqrt_le' _
  exact le_of_not_gt fun g ↦ s ⟨by omega,size,g,r⟩

/-- The actual minimum, defined by universal existence. -/
noncomputable def allBudget (M : ℕ) : ℕ := sInf {k | AllSizes M k}

theorem allBudget_iff : allBudget M ≤ k ↔ AllSizes M k := by
  have ne : {k | AllSizes M k}.Nonempty := ⟨_,population_upper le_rfl⟩
  have h : AllSizes M (allBudget M) := Nat.sInf_mem ne
  exact ⟨fun le ↦ h.mono le_rfl le,fun a ↦ Nat.sInf_le (s := {k | AllSizes M k}) a⟩

theorem allBudget_bounds (pos : 0 < M) :
    max 1 (M / 4) ≤ allBudget M ∧ allBudget M ≤ populationBudget M := by
  have h := (allBudget_iff.mp (le_refl (allBudget M))).lower
  refine ⟨?_,allBudget_iff.mpr (population_upper le_rfl)⟩
  split at h <;> omega

/-- The first diagonal beyond the population-independent surplus
estimate reduces to a single three-agent statement. -/
theorem first_diagonal (hk : 0 < k)
    (m : M = 3 + k + min k (Nat.sqrt (4 * k + 11) - 1) + 1) :
    AllSizes M k ↔
      ∀ (I G : Type) [Finite I] [Nonempty I] [Finite G],
        Nat.card I = 3 → Nat.card G = M →
          Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) := by
  constructor
  · exact fun h I G _ _ _ _ e ↦ h I G e.le
  intro test
  apply (allSizes_iff hk).mpr
  refine ⟨by omega,?_⟩
  rintro I G _ _ _ ⟨n,a,b,_⟩
  exact test I G (by omega) (by omega)

end FairMany
