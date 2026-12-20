module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Linarith

/-! # Persistence of a stationary point in a multidimensional kernel -/
@[expose] public section
namespace RotationKernelLift
open Set Metric Filter Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace P] {p₀ : P} {r : ℝ}

omit [NormedSpace ℝ E] in
/-- Compactness keeps the boundary above the value at the origin even
when all the external parameters vary independently. -/
theorem boundary (f : P → E → ℝ)
    (hf : ∀ x ∈ sphere (0 : E) r, ContinuousAt (Function.uncurry f) (p₀, x))
    (hc : ContinuousAt (fun p => f p 0) p₀)
    (h : ∀ x ∈ sphere (0 : E) r, f p₀ 0 < f p₀ x) :
    ∀ᶠ p in 𝓝 p₀, ∀ x ∈ sphere (0 : E) r, f p 0 < f p x := by
  let O := {z : P × E | f z.1 0 < f z.1 z.2}
  have hi : ({p₀} : Set P) ×ˢ sphere (0 : E) r ⊆ interior O := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    change p = p₀ at hp
    subst p
    have h0 : ContinuousAt (fun z : P × E => f z.1 0) (p₀, x) :=
      hc.tendsto.comp (continuousAt_fst (p := (p₀, x))).tendsto
    exact mem_interior_iff_mem_nhds.mpr (h0.eventually_lt (hf x hx) (h x hx))
  obtain ⟨U, V, ho, _, hu, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere 0 r) isOpen_interior hi
  filter_upwards [ho.mem_nhds (hu (mem_singleton p₀))] with p hp
  intro x hx
  exact interior_subset (s := O) (a := (p, x)) (hUV ⟨hp, hv hx⟩)

/-- If every interior critical point lifts to a solution, then all
nearby parameters admit a solution with amplitude below r. -/
theorem cover (f : P → E → ℝ) (S : P → E → Prop) (hr : 0 < r)
    (hf : ∀ x ∈ sphere (0 : E) r, ContinuousAt (Function.uncurry f) (p₀, x))
    (hc : ContinuousAt (fun p => f p 0) p₀)
    (h : ∀ x ∈ sphere (0 : E) r, f p₀ 0 < f p₀ x)
    (hl : ∀ᶠ p in 𝓝 p₀, ContinuousOn (f p) (closedBall 0 r) ∧
      ∀ x ∈ ball (0 : E) r, DifferentiableAt ℝ (f p) x ∧
        (fderiv ℝ (f p) x = 0 → S p x)) :
    ∀ᶠ p in 𝓝 p₀, ∃ x ∈ ball (0 : E) r, S p x := by
  filter_upwards [boundary f hf hc h, hl] with p hb hp
  have h0 := mem_closedBall_self (x := (0 : E)) hr.le
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : E) r).exists_isMinOn ⟨0, h0⟩ hp.1
  have hi : x ∈ ball (0 : E) r := by
    apply mem_ball.mpr
    exact lt_of_le_of_ne (mem_closedBall.mp hx) fun he =>
      (hb x (mem_sphere.mpr he)).not_ge (hm h0)
  exact ⟨x, hi, (hp.2 x hi).2
    (hm.isLocalMin (closedBall_mem_nhds_of_mem hi)).fderiv_eq_zero⟩

omit [ProperSpace E] [NormedSpace ℝ E] in
theorem quartic_boundary (f : E → ℝ) {a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : ∀ x ∈ sphere (0 : E) r, a * ‖x‖ ^ 4 ≤ f x - f 0) :
    ∀ x ∈ sphere (0 : E) r, f 0 < f x := by
  intro x hx
  have hh := h x hx
  rw [show ‖x‖ = r by simpa [mem_sphere] using hx] at hh
  linarith [mul_pos ha (pow_pos hr 4)]

end RotationKernelLift
