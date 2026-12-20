module

public import LeanSmallProblems.FairAccessSharp

/-! The unit-load bound is also attained. Trimming quotas to the size
of each list has no effect on proposals or on preferences. -/
@[expose] public section
namespace FairMany.Access
open Set

variable {A G V I : Type*} [LinearOrder V] {u : A → Set G → V}
  {P E X : A → Set G} {q : A → ℕ} {g : A → I}

noncomputable def trim (E : A → Set G) (q : A → ℕ) (i : A) := min (q i) (E i).ncard

variable [Finite G]

lemma trim_eq (i : A) (B : Set G) :
    min (trim E q i) (B ∩ E i).ncard = min (q i) (B ∩ E i).ncard := by
  rw [trim,min_assoc,min_eq_right (ncard_le_ncard inter_subset_right)]

lemma Respects.trimmed (r : Respects u P E q) : Respects u P E (trim E q) := by
  intro i B D sub t
  rw [trim_eq,trim_eq] at t
  exact r i B D sub t

variable [Fintype A]

lemma trim_tests (n : ℕ) : Tests u P E (trim E q) g X n ↔ Tests u P E q g X n := by
  have eq (Y) : need E (trim E q) Y = need E q Y := funext fun i ↦ trim_eq i _
  simp only [Tests,eq]

theorem trimmed_iff (pr : Pool.Private P g) (p : Partitioned X)
    (r : Respects u P E q) (sep : ∀ i j, Disjoint (P i) (E j))
    (strict : ∀ i, StrictMono (u i)) (bound : ∀ j, Pool.load g (trim E q) j ≤ 1) :
    Efficient u X ↔ Tests u P E q g X 2 :=
  (unit_iff pr p r.trimmed sep strict bound).trans (trim_tests _)

end FairMany.Access

namespace FairMany.Access.Path

lemma edge_load (i : Row 1) :
    Pool.load Prod.fst (trim eligible (fun _ : Agent 1 ↦ 1)) i ≤ 1 := by
  classical
  rw [Pool.load,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · have e : i = 0 ∨ i = Fin.last 1 := by
      have t : i.val < 1 + 1 := i.isLt
      by_cases z : i.val = 0
      · exact .inl (Fin.ext z)
      exact .inr (Fin.ext (show i.val = 1 by omega))
    rcases e with rfl|rfl
    · have h : eligible (0,false) = (∅ : Set (Stock 1)) := first_eligible 1
      simp [trim,h]
    have h : eligible (1,true) = (∅ : Set (Stock 1)) := last_eligible 1
    simp [trim,h]
  · intro j _ n; simp [n]
  simp

theorem unit_sharp :
    Partitioned (start (s := 1)) ∧
    (∀ a : Agent 1, StrictMono (value a) ∧ value a ∅ = 0 ∧ FairDivision.DR (value a)) ∧
    Respects (value (s := 1)) own eligible (trim eligible (fun _ ↦ 1)) ∧
    Pool.Private (own (s := 1)) Prod.fst ∧
    (∀ i j : Agent 1, Disjoint (own i) (eligible j)) ∧
    (∀ i : Row 1, Pool.load Prod.fst (trim eligible (fun _ : Agent 1 ↦ 1)) i ≤ 1) ∧
    (∀ i j : Agent 1, value i (start j) ≤ value i (start i)) ∧
    Tests value (own (s := 1)) eligible (trim eligible (fun _ ↦ 1)) Prod.fst start 1 ∧
    ¬ Efficient value (start (s := 1)) :=
  ⟨full 1,fun a ↦ ⟨strict a,zero a,dr a⟩,(respects 1).trimmed,private_rows 1,separate,
    edge_load,fair,(trim_tests _).mpr (passes 1),improves 1⟩

end FairMany.Access.Path
