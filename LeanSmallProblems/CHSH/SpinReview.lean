module

public import LeanSmallProblems.CHSH.SpinLocal

/-!
# Reviewer-facing statements of the two implications

The positive implication accepts unrelated universe levels for settings,
labels, receivers and the input space. In the negative implication the
same finite test also excludes strategies on larger state spaces.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Global
open Spin

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J L I : Type*} {n : J → E}

/-- The positive implication stated directly for a given input strategy. -/
theorem compress_strategy (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (small : Small n) (cap : Covered n) (f : L → J) (owner : L → I)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Strategy E H owner) :
    Compressed owner (n ∘ f) (s.table (n ∘ f)) :=
  any_assignment unit ((classification unit).mpr ⟨small, cap⟩) f owner _
    (show Spin.Feasible.{v} owner (n ∘ f) (s.table (n ∘ f)) from
      ⟨H, inferInstance, inferInstance, s, rfl⟩)

/-- A finite list of correlations cannot detect a change of universe for
a single-receiver strategy. Restrict first, then rebuild and extend. -/
theorem resize_single [Finite J] (unit : ∀ j, ⟪n j, n j⟫ = 1)
    {owner : J → I} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Strategy E H owner) (one : s.single) :
    Compressed owner n (s.table n) := by
  let V := Submodule.span ℝ (Set.range n)
  let _ : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range n)
  have mem (j) : n j ∈ V := Submodule.subset_span (Set.mem_range_self j)
  let m : J → V := fun j => ⟨n j, mem j⟩
  let q := s.pull V.subtypeₗᵢ
  exact extend_single V mem
    (realize (n := m) (fun j => unit j) (q.toFits one (fun j => unit j)))

/-- A single feasible two-receiver table on at most four axes rules out
all single-receiver realizations, even in an independently chosen universe. -/
theorem obstruction (unit : ∀ j, ⟪n j, n j⟫ = 1)
    (bad : ¬ (Small n ∧ Covered n)) :
    ∃ F : Finset J, F.card ≤ 4 ∧ ∃ t,
      Spin.Feasible.{u} Prod.fst (fun j : Bool × F => n j.2) t ∧
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (s : Strategy E H (Prod.fst : Bool × F → Bool)), s.single →
        s.table (fun j => n j.2) ≠ t := by
  obtain ⟨F, size, t, yes, no⟩ := four_witness unit bad
  refine ⟨F, size, t, yes, fun H _ _ s one eq => no ?_⟩
  rw [← eq]
  exact resize_single (n := fun j : Bool × F => n j.2) (fun j => unit j.2) s one

end CHSH.Quantum.Global
