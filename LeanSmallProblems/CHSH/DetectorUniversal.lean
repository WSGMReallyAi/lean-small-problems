module
public import LeanSmallProblems.CHSH.DetectorBorn

/-! # Universal locality, the mask polytope and the sharp detector threshold -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {X : I → Type v}

theorem Realizes.eq_source {O D : Type*} [Fintype O] [Fintype D] [DecidableEq D]
    {E : Experiment X O D} {P : Source X (fun _ => O)} (h : Realizes E P) :
    E.source = P := by
  funext x
  have e : (E.source x).E = (P x).E := by
    funext f
    rw [Prob.via_mass, (P x).via_mass]
    refine sum_congr rfl fun a _ => ?_
    rw [← E.realizes x a, h x a]
  revert e
  cases E.source x
  cases P x
  simp

/-- Arbitrary finite real pure-state projective experiments with common
answer and basis types, of unrestricted finite size. -/
def UniversalTensor (T : Mask X) : Prop :=
  ∀ (O D : Type (max u v)) [Fintype O] [Nonempty O] [Fintype D] [DecidableEq D]
    (E : Experiment X O D), Local E.source T

/-- All finite-alphabet nonsignalling tables, including different alphabets by party. -/
def UniversalNS (T : Mask X) : Prop :=
  ∀ (A : I → Type (max u v)) [∀ i, Finite (A i)] (P : Source X A), NS P → Local P T

theorem UniversalNS.tensor {T : Mask X} (h : UniversalNS T) : UniversalTensor T := by
  intro O D _ _ _ _ E
  exact h _ _ E.ns

theorem UniversalTensor.probes [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {T : Mask X} (h : UniversalTensor T) (t : ℕ) : Local (probe X t) T := by
  rw [← (apparatus_realizes X t).eq_source]
  exact h _ _ _

variable [Nonempty I] [∀ i, Nonempty (X i)]

section FiniteSettings
variable [∀ i, Finite (X i)]
theorem Hull.universalNS {T : Mask X} (h : Hull T) : UniversalNS T := by
  intro A _ P hP
  exact hP.local_of_hull h

/-- Any property of a mask sandwiched between the two universal quantifiers
has the same criterion. No equality of the underlying sets of sources is needed. -/
theorem sandwich {T : Mask X} (ht : Stochastic T) {p : Prop}
    (hl : UniversalNS T → p) (hu : p → UniversalTensor T) : p ↔ Hull T := by
  classical
  let := fun i => Fintype.ofFinite (X i)
  exact ⟨fun h => hull_of_probes ht (hu h).probes, fun h => hl h.universalNS⟩

theorem tensor_iff_hull {T : Mask X} (ht : Stochastic T) :
    UniversalTensor T ↔ Hull T := sandwich ht UniversalNS.tensor id

theorem ns_iff_hull {T : Mask X} (ht : Stochastic T) :
    UniversalNS T ↔ Hull T := sandwich ht id UniversalNS.tensor

end FiniteSettings

variable [∀ i, Fintype (X i)]

/-- Only the universal locality properties coincide. -/
theorem mask_classification [∀ i, DecidableEq (X i)] {T : Mask X} (ht : Stochastic T) :
    (UniversalNS T ↔ UniversalTensor T) ∧
    (UniversalTensor T ↔ Hull T) ∧ (Hull T ↔ ∀ t, Local (probe X t) T) :=
  ⟨(ns_iff_hull ht).trans (tensor_iff_hull ht).symm, tensor_iff_hull ht, hull_iff_probes ht⟩

theorem universal_independent {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hm : ∀ i, 1 < Fintype.card (X i)) :
    UniversalTensor (X := X) (fun _ => law univ r) ↔
      ∑ i, need (cutoff X i) (r i) ≤ 1 := by
  classical
  have ht := independent_stochastic (X := X) hr
  rw [tensor_iff_hull ht, hull_iff_probes ht, probes_iff_cost hr hm]

theorem universal_symmetric {M : ℕ} (hM : 1 < M) (hs : ∀ i, Fintype.card (X i) = M)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    UniversalTensor (X := X) (fun _ => law univ (fun _ => η)) ↔
      η ≤ (Fintype.card I : ℝ) / (((Fintype.card I : ℝ) - 1) * M + 1) := by
  classical
  have ht := independent_stochastic (X := X) (fun _ => ⟨h0, h1⟩)
  rw [tensor_iff_hull ht, hull_iff_probes ht, ← not_lt, ← common_threshold hM hs h0 h1,
    ← not_forall, not_not]

end CHSH.Detector
