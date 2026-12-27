module
public import LeanSmallProblems.CHSH.TripTwoLaws
public import LeanSmallProblems.CHSH.TripRequests

/-! # Sharp probabilities with separately sampled directions -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {ν : I → ℝ} {p : ℝ}

theorem lower_loss {m s : ℝ}
    (hp : ∀ t : ℝ, 0 < t → 3 * t ≤ a t * m + b t * s) : 3 / 2 ≤ loss m s := by
  have p : ∀ t : ℝ, 0 ≤ t →
      0 ≤ m * (t * t) + (2 * m + 2 * s - 3) * t + s := by
    intro t ht
    have h : t ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; exact ht
    have k : Set.Ioi (0:ℝ) ⊆ {x | 0 ≤ m * (x * x) + (2 * m + 2 * s - 3) * x + s} := by
      intro z hz
      have e := hp z hz
      unfold a b at e
      change 0 ≤ m * (z * z) + (2 * m + 2 * s - 3) * z + s
      linarith only [e]
    exact closure_minimal k (isClosed_le continuous_const (by fun_prop)) h
  by_contra! ht
  have h1 : 2 * m + 2 * s - 3 < 0 := by
    unfold loss at ht
    linarith only [ht, Real.sqrt_nonneg (m * s)]
  have q (t : ℝ) : 0 ≤ m * (t * t) + (2 * m + 2 * s - 3) * t + s := by
    rcases le_total 0 t with h|h
    · exact p t h
    have e := p ( - t) (neg_nonneg.mpr h)
    linarith only [e, mul_nonneg_of_nonpos_of_nonpos h1.le h]
  have k := discrim_le_zero q
  unfold discrim at k
  have e : (3 / 2 - m - s) ^ 2 ≤ m * s := by linarith only [k]
  have d := Real.le_sqrt_of_sq_le e
  unfold loss at ht
  linarith only [d, ht]

omit [Fintype I] in
theorem block_loss {U V : Op H} (L : Block.Law U V) {w : H} (hw : ⟪w, w⟫ = 1) :
    3 / 2 ≤ loss ((3 - 3 * ⟪w, U w⟫) / 2) ((3 - 3 * ⟪w, V w⟫) / 2) := by
  apply lower_loss
  intro t ht
  have h := Block.support L ht w
  rw [hw] at h
  unfold Block.c a b at h
  unfold a b
  linarith only [h]

omit [Fintype I] in
theorem block_max {U V : Op H} (L : Block.Law U V) {w : H} (hw : ⟪w, w⟫ = 1)
    (hp : 0 ≤ p) (hq : p ≤ 1) :
    (1 + p * ⟪w, U w⟫ + (1 - p) * ⟪w, V w⟫) / 2 ≤ optimum p := by
  have hx := L.gram w 0
  have hy := L.gram 0 w
  simp only [Block.Q, map_zero, inner_zero_left, inner_zero_right, hw] at hx hy
  have e (D : Op H) : 2 * ⟪w, D w⟫ ≤ 1 + ⟪D w, D w⟫ := by
    have f : 0 ≤ ⟪w - D w, w - D w⟫ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, hw, real_inner_comm w (D w)] at f
    linarith only [f]
  exact win_bound hp hq (by linarith only [hx, e U]) (by linarith only [hy, e V]) (block_loss L hw)

def Game.separate (μ ν : I → ℝ) (p : ℝ) :=
  (1 + p * E μ (G.left G.state) + (1 - p) * E ν (G.right G.state)) / 2

theorem Game.split_upper (L : Law μ n) (K : Law ν n) (F : Isotropic μ n)
    (P : Isotropic ν n) (hp : 0 ≤ p) (hq : p ≤ 1) :
    G.separate μ ν p ≤ optimum p := by
  have e := block_max (G.operator_block L K F P) G.unit hp hq
  rw [agg, agg, EV_right, EV_right] at e
  exact e

theorem split_baseline (L : Law μ n) (K : Law ν n) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ G : Game Space n, G.separate μ ν p = optimum p := by
  obtain ⟨u, v, h⟩ := choose hp hq
  let w := psi u v 0
  have r : Congruent n n := fun _ _ => rfl
  let A := build L r w (psi_unit h.pos 0)
  refine ⟨A, ?_⟩
  have hx (i : I) : A.left A.state i = left0 u v := by
    simp only [Game.left, A, w, build]
    rw [psi_left h.pos 0 (L.unit i), left0]
    have e := h.pos
    field_simp
    ring
  have hy (i : I) : A.right A.state i = right0 u v := by
    simp only [Game.right, A, w, build]
    rw [psi_right h.pos 0 (L.unit i), right0]
    have e := h.pos
    field_simp
    ring
  rw [Game.separate, funext hx, funext hy, E_const L, E_const K, h.baseline_value]

end CHSH.Trip.W
