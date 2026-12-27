module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset

/-! # Transferring countably many obstructions off a static slice

An index can record a pair of bounds on order and degree. Each witness
may use different Taylor coefficients and a different charge split.
Only the witness functions need to exist along the whole vacuum spin line.
-/
@[expose] public section
noncomputable section
namespace RotationImbalanceSpin
open Set Filter Topology

theorem isolated {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {x₀ : ℝ} (h : f x₀ ≠ 0) : IsDiscrete {x | f x = 0} := by
  rw [isDiscrete_iff_discreteTopology]
  apply discreteTopology_of_noAccPts
  intro x _ ha
  have he : f = fun _ => 0 :=
    hf.eq_of_frequently_eq (z₀ := x) analyticOnNhd_const
      (accPt_iff_frequently_nhdsNE.mp ha)
  exact h (congrFun he x₀)

theorem countableZeros {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {x₀ : ℝ} (h : f x₀ ≠ 0) : Set.Countable {x | f x = 0} :=
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (isolated hf h)

variable {ι : Type*} [Countable ι]

theorem exceptional {w : ι → ℝ → ℝ} (ha : ∀ i, AnalyticOnNhd ℝ (w i) univ)
    (hw : ∀ i, ∃ x, w i x ≠ 0) :
    Set.Countable {x | ∃ i, w i x = 0} := by
  simp only [ofPred_exists]
  apply Set.countable_iUnion
  intro i
  obtain ⟨x, hx⟩ := hw i
  exact countableZeros (ha i) hx

/-- For all but countably many spins, the charge splits failing at least
one test form a countable set. In particular the exceptional spins need
not be uniform across independent families of matrices. -/
theorem spin_then_split {w : ι → ℝ → ℝ → ℝ}
    (hJ : ∀ i e, AnalyticOnNhd ℝ (fun j => w i j e) univ)
    (hE : ∀ i j, AnalyticOnNhd ℝ (w i j) univ)
    (hs : ∀ i, ∃ e, w i 0 e ≠ 0) :
    ∃ S : Set ℝ, S.Countable ∧ (0 : ℝ) ∉ S ∧
      ∀ j ∉ S, Set.Countable {e | ∃ i, w i j e = 0} := by
  choose e he using hs
  let f : ι → ℝ → ℝ := fun i j => w i j (e i)
  refine ⟨{j | ∃ i, f i j = 0}, exceptional (w := f) (fun i => hJ i (e i))
    (fun i => ⟨0, he i⟩), ?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact he i hi
  · intro j hj
    exact exceptional (w := fun i => w i j) (fun i => hE i j)
      (fun i => ⟨e i, fun h => hj ⟨i, h⟩⟩)

end RotationImbalanceSpin
