module
public import LeanSmallProblems.CHSH.TripRequests

/-! # Scalar tests with different devices versus two profiles on a single finite device -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum Centered.Bundle
set_option synthInstance.maxSize 4096
variable {I : Type*} {n : I → Vec} {p u v : ℝ}

variable {d : I → ℝ}

/-- One positive scale, but for every weighted test the entire device may
change. Even the score is required only in the limit. -/
def AverageAt (n : I → Vec) (p : ℝ) (d : I → ℝ) (δ : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (a : J → I) (w : J → ℝ),
    (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (G : Game H (n ∘ a)), optimum p + δ * E w (d ∘ a) ≤ G.value w p + ε

theorem common_of_average (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 ≤ p) (hq : p ≤ 1)
    {δ : ℝ} (m : AverageAt n p d δ) :
    ∃ x, Parabola.Witness (feature ∘ n) (fun i => δ / 27 * d i) x := by
  apply Parabola.Tests.exists_witness
  intro J _ a w hw hs
  have L : Law w (n ∘ a) := ⟨hw, hs, fun i => hn _⟩
  let z := EV w (feature ∘ n ∘ a)
  have bound : optimum p + δ * E w (d ∘ a) ≤ optimum p + 27 * ⟪z, z⟫ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨K, inst, inner, G, e⟩ := m J a w hw hs ε hε
    have h : hSq w (n ∘ a) ≤ 9 * ⟪z, z⟫ := upper_features L
    linarith only [G.stability L hp hq, h, e]
  change E w (fun j => δ / 27 * (d ∘ a) j) ≤ ⟪z, z⟫
  rw [E_l]
  linarith only [bound]

universe uK
variable {H : Type uK} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Game.value_average (G : Game H n) {J : Type*} [Fintype J] (a : J → I) (w : J → ℝ)
    (hs : ∑ j, w j = 1) (p : ℝ) :
    (G.useLabels a).value w p = E w (fun j => G.success p (a j)) := by
  simp only [Game.value, useLabels, E, success, left, right, mul_add, mul_one, sum_add_distrib,
    mul_div_assoc', ← sum_div, hs, mul_left_comm (w _) p, mul_left_comm (w _) (1 - p), ← mul_sum]

theorem Game.average_at (G : Game H n) {δ : ℝ}
    (m : ∀ i, optimum p + δ * d i ≤ G.success p i) :
    AverageAt.{_,uK} n p d δ := by
  intro J _ a w hw hs ε hε
  refine ⟨H, _, _, G.useLabels a, ?_⟩
  rw [value_average _ _ _ hs]
  apply le_trans _ (le_add_of_nonneg_right hε.le)
  have q := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (m (a j)) (hw j)
  simp only [E, Function.comp_apply]
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) δ, ← mul_sum, ← sum_mul,
    hs, one_mul] at q
  exact q

/-- The forward direction is also available for arbitrary universes of
input devices. The output is always a five-block realified qubit device. -/
theorem convert_average (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) {δ : ℝ} (hd : 0 < δ) (m : AverageAt n p d δ) :
    Both n u v d := by
  obtain ⟨hu, hv⟩ := h.interior hp hq
  obtain ⟨s, k, c, hc, r⟩ := realizes hn hu hv
    (d := d) ⟨δ / 27, by positivity, common_of_average hn hp.le hq.le m⟩
  exact ⟨c, hc, _, r⟩

theorem of_both (hp : 0 < p) (hq : p < 1) (h : Choice p u v) (m : Both n u v d) :
    ∃ δ : ℝ, 0 < δ ∧ AverageAt.{_,0} n p d δ := by
  obtain ⟨c, hc, G, r⟩ := m
  have hg := h.gain_pos hp hq
  exact ⟨gain p u v * c / 2, by positivity, G.average_at (r.gain h hp.le hq.le)⟩

theorem profile_iff (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) :
    Both n u v d ↔ Supported n d := by
  constructor
  · intro m
    obtain ⟨δ, hd, hδ⟩ := of_both hp hq h m
    exact ⟨δ / 27, by positivity, common_of_average hn hp.le hq.le hδ⟩
  intro m
  obtain ⟨hu, hv⟩ := h.interior hp hq
  obtain ⟨s, k, c, hc, r⟩ := realizes hn hu hv m
  exact ⟨c, hc, _, r⟩

theorem compression (hn : ∀ i, ⟪n i, n i⟫ = 1) (hp : 0 < p) (hq : p < 1)
    (h : Choice p u v) :
    (∃ δ : ℝ, 0 < δ ∧ AverageAt.{_,0} n p d δ) ↔ Both n u v d := by
  exact ⟨fun ⟨_, hd, m⟩ => convert_average hn hp hq h hd m, of_both hp hq h⟩

end CHSH.Trip.W
