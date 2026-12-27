module
public import LeanSmallProblems.CHSH.TripDirection

/-! # Which distributions minimize two-receiver guessing for every nontrivial prior? -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip

open scoped RealInnerProductSpace
open CHSH.Quantum

namespace W

variable {I : Type*} [Fintype I] {μ : I → ℝ} {d : I → Vec} {p : ℝ}

/-- A single choice of the state and all responses. Same-owner observables
need not commute. All three lists use the same labels. -/
structure Game (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : I → Vec) where
  A : I → Op H
  B : I → Op H
  C : I → Op H
  pair : ∀ i j, Spin.Pair (A i) (A j) (B i) (C j) ⟪d i, d j⟫
  state : H
  unit : ⟪state, state⟫ = 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Game.value (G : Game H d) (μ : I → ℝ) (p : ℝ) :=
  (1 + p * (∑ i, μ i * ⟪G.state, G.A i (G.B i G.state)⟫) +
    (1 - p) * (∑ i, μ i * ⟪G.state, G.A i (G.C i G.state)⟫)) / 2

theorem upper (L : Law μ d) (h : Isotropic μ d) (hp : 0 ≤ p) (hq : p ≤ 1)
    (G : Game H d) : G.value μ p ≤ optimum p := by
  have pair (i j : I) : Spin.Pair (G.A i) (G.A j) (G.B i) (G.C j)
      ((design L h).c * (design L h).T i j) := by
    have he : (design L h).c * (design L h).T i j = ⟪d i, d j⟫ := by
      unfold design
      simp only
      ring
    rw [he]
    exact G.pair i j
  exact frame_win (design L h) pair le_rfl G.state G.unit hp hq

def build (L : Law μ d) {e : I → Vec} (r : Congruent d e)
    (w : Space) (hw : ⟪w, w⟫ = 1) : Game Space d where
  A i := ref (e i)
  B i := bob (e i)
  C i := carol (e i)
  pair i j := by
    rw [← r i j]
    exact pair_law ((L.move r).unit i) ((L.move r).unit j)
  state := w
  unit := hw

theorem build_value (L : Law μ d) {e : I → Vec} (r : Congruent d e)
    (w : Space) (hw : ⟪w, w⟫ = 1) :
    (build L r w hw).value μ p = mean μ e p w := by
  simp only [mean, win, Game.value, build, ← sum_div, ← mul_div_assoc, mul_add,
    mul_one, sum_add_distrib, L.total, mul_left_comm (μ _) p,
    mul_left_comm (μ _) (1 - p), ← mul_sum]

/-- One and the same finite tensor-product construction attains
the stated baseline for every direction distribution. -/
theorem baseline (L : Law μ d) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ G : Game Space d, G.value μ p = optimum p := by
  obtain ⟨u, v, h⟩ := choose hp hq
  have gr : Congruent d d := fun _ _ => rfl
  refine ⟨build L gr (psi u v 0) (psi_unit h.pos 0), ?_⟩
  rw [build_value, L.constant h]

theorem strict (L : Law μ d) (hp : 0 < p) (hq : p < 1)
    (hn : ¬ Isotropic μ d) : ∃ G : Game Space d, optimum p < G.value μ p := by
  have h : ∃ e, Congruent d e ∧ drift μ e ≠ 0 := by
    by_contra! he
    exact hn (of_flat L he)
  obtain ⟨e, hr, he⟩ := h
  obtain ⟨w, hw, good⟩ := (L.move hr).improve hp hq he
  exact ⟨build L hr w hw, by rwa [build_value]⟩

theorem finite_test (L : Law μ d) (hp : 0 < p) (hq : p < 1) :
    (∀ G : Game Space d, G.value μ p ≤ optimum p) ↔ Isotropic μ d := by
  refine ⟨fun h => ?_, fun h G => upper L h hp.le hq.le G⟩
  by_contra hn
  obtain ⟨G, e⟩ := strict L hp hq hn
  exact (h G).not_gt e

/-- One three-qubit dimension detects every failure, while sufficiency
even holds on incomplete spaces. -/
theorem classification (L : Law μ d) (hp : 0 < p) (hq : p < 1) :
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] (G : Game K d),
      G.value μ p ≤ optimum p) ↔ Isotropic μ d := by
  exact ⟨fun h => (finite_test L hp hq).mp (h Space), fun e _ _ _ => upper L e hp.le hq.le⟩

end W

end CHSH.Trip
