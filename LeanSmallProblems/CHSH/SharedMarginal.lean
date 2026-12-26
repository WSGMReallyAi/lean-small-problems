module
public import LeanSmallProblems.CHSH.Shared

/-! # One-sided marginal repair and supporting hyperplanes
The norm in the second part can be the maximum of the context TV norms.
The concrete Bell facet and its quantum violation are supplied separately.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Marginal

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Positive part of the excess mass of q over p. -/
def excess (p q : ℝ) := max (q-p) 0

theorem thin (p q r z : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z) :
    excess p ((1-r)*q+z) ≤ (1-r)*excess p q + z := by
  unfold excess
  refine max_le ?_ (add_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) hz)
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (q-p) 0) (sub_nonneg.mpr hr')]

/-- A column of mass m is thinned at rate r. Its excess is at least r*m.
The affine lower estimate at t avoids division even on empty columns. -/
theorem column (p q z : A → ℝ) (r t : ℝ) (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ a, 0 ≤ q a) (hz : ∀ a, 0 ≤ z a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : r * ∑ a, q a ≤ ∑ a, excess (p a) (q a)) :
    ∑ a, excess (p a) ((1-r)*q a + z a) ≤
      (∑ a, excess (p a) (q a)) + (∑ a, z a) + (t^2-2*t*r) * ∑ a, q a := by
  have h₁ := sum_le_sum (s := univ) fun a _ => thin (p a) (q a) r (z a) (hp a) hr hr' (hz a)
  rw [sum_add_distrib, ← mul_sum] at h₁
  linarith [mul_le_mul_of_nonneg_left h hr,
    mul_nonneg (sq_nonneg (r-t)) (sum_nonneg (s := univ) fun a _ => hq a)]

/-- z records all arrivals, indexed by their destination. No independence
of the two answers is assumed. The mass moved in this context is e. -/
theorem repair (p q z : B → A → ℝ) (r : B → ℝ) (t d e : ℝ)
    (hp : ∀ b a, 0 ≤ p b a) (hq : ∀ b a, 0 ≤ q b a) (hz : ∀ b a, 0 ≤ z b a)
    (hr : ∀ b, 0 ≤ r b) (hr' : ∀ b, r b ≤ 1)
    (h : ∀ b, r b * ∑ a, q b a ≤ ∑ a, excess (p b a) (q b a))
    (mass : ∑ b, ∑ a, q b a = 1) (outflow : ∑ b, r b * ∑ a, q b a = e)
    (inflow : ∑ b, ∑ a, z b a = e) (bound : ∑ b, ∑ a, excess (p b a) (q b a) ≤ d) :
    ∑ b, ∑ a, excess (p b a) ((1-r b)*q b a + z b a) ≤ d + (1-2*t)*e + t^2 := by
  have h₁ := sum_le_sum (s := univ) fun b _ =>
    column (p b) (q b) (z b) (r b) t (hp b) (hq b) (hz b) (hr b) (hr' b) (h b)
  simp only [sub_mul (t^2), mul_assoc (2*t), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, mass, outflow, inflow] at h₁
  linarith

theorem strict_factor {d e : ℝ} (hd : 0 < d) (he : e ≤ d) :
    d + (1-2*min d (1/2))*e + (min d (1/2))^2 < 2*d := by
  rcases le_total d (1/2) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-2*d by linarith), sq_pos_of_pos hd]
  · rw [min_eq_right h]
    linarith


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Filter Topology

/-- Relative interior, expressed using lines in the supporting hyperplane. -/
def FlatAt (L : Set E) (f : E →ₗ[ℝ] ℝ) (R : E) : Prop :=
  ∀ v, f v = 0 → ∀ᶠ t : ℝ in 𝓝 0, R + t • v ∈ L

/-- A supporting functional gives the exact minimum distance in a slice
whenever its norming direction brings the point back to the face. -/
theorem slice_min {L : Set E} {f : E →ₗ[ℝ] ℝ} {R : E} (K : Submodule ℝ E)
    (support : ∀ Q ∈ L, f Q ≤ f R) (flat : FlatAt L f R)
    (U W : E) (c : ℝ) (hc : 0 < c) (hw : W ∈ K) (gain : f U = c * f W)
    (pos : 0 < f W) (opt : ∀ x ∈ K, f x * ‖W‖ ≤ f W * ‖x‖) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, let P := R + t • U
      IsLeast {d : ℝ | ∃ Q ∈ L, P - Q ∈ K ∧ ‖P - Q‖ = d} (t * c * ‖W‖) := by
  have ker : f (U - c • W) = 0 := by simp [gain]
  filter_upwards [(flat _ ker).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  constructor
  · refine ⟨_, h, ?_, ?_⟩
    · rw [smul_sub, add_sub_add_left_eq_sub, sub_sub_cancel]
      exact K.smul_mem _ (K.smul_mem _ hw)
    · rw [smul_sub, add_sub_add_left_eq_sub, sub_sub_cancel, smul_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos (mul_pos ht' hc)]
  · rintro d ⟨Q, hQ, hK, rfl⟩
    apply le_of_mul_le_mul_left _ pos
    refine le_trans ?_ (opt _ hK)
    rw [map_sub, map_add, map_smul, smul_eq_mul, gain]
    nlinarith [mul_le_mul_of_nonneg_right (support Q hQ) (norm_nonneg W)]

/-- An exterior point V in a convex model supplies every sufficiently
short outward ray from R. Only linewise interior of the local face is used. -/
theorem lift_ray {L Q : Set E} {f : E →ₗ[ℝ] ℝ} {R V : E}
    (flat : FlatAt L f R) (incl : L ⊆ Q) (conv : Convex ℝ Q)
    (hv : V ∈ Q) (viol : f R < f V) (U : E) (pos : 0 < f U) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, R + t • U ∈ Q := by
  let a := f U / (f V - f R)
  have ha : 0 < a := div_pos pos (sub_pos.mpr viol)
  have ker : f (U - a • (V - R)) = 0 := by
    rw [map_sub, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr viol.ne'),
      sub_self]
  have lim : Tendsto (fun t : ℝ => t / (1-t*a)) (𝓝[>] 0) (𝓝 0) := by
    have cont : ContinuousAt (fun t : ℝ => t / (1-t*a)) 0 := by fun_prop (disch := norm_num)
    simpa using cont.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t*a < 1 := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      (continuousAt_id.mul_const a)).eventually (gt_mem_nhds (show id (0:ℝ)*a < 1 by simp))
    exact h
  filter_upwards [lim.eventually (flat _ ker), small, self_mem_nhdsWithin] with t h hlt ht
  have ht' : 0 < t := ht
  have hq := conv (incl h) hv (sub_nonneg.mpr hlt.le) (mul_pos ht' ha).le
    (sub_add_cancel 1 (t*a))
  rw [smul_add, smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hq
  convert hq using 1
  module

/-- K cells, each with at least n-1 incidences. -/
theorem ratio_bounds {K M n : ℝ} (hk : 0 < K) (hn : 3 ≤ n)
    (hm : (n - 1) * K ≤ M) :
    2 - 4/n ≤ (M + (M-2*K))/M ∧ (M + (M-2*K))/M < 2 := by
  have hn' : 0 < n := by linarith
  have hp : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) hk) hm
  constructor
  · rw [le_div_iff₀ hp, sub_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hn']
    nlinarith
  · rw [div_lt_iff₀ hp]
    linarith

/-- A block of equal distances s tunes the ratio to any target r in [1,c]. -/
theorem tune {d c r : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (hc : r ≤ c) :
    let s := c*d/r
    0 < s ∧ max (c*d) s = r * max d s := by
  have hr' : 0 < r := by linarith
  have hc' : 0 < c := by linarith
  have lo : d ≤ c*d/r := by rw [le_div_iff₀ hr']; nlinarith
  have hi : c*d/r ≤ c*d := by
    rw [div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left hr (mul_pos hc' hd).le]
  exact ⟨hd.trans_le lo, by rw [max_eq_left hi, max_eq_right lo, mul_div_cancel₀ _ hr'.ne']⟩

end CHSH.Quantum.Shared.Marginal
